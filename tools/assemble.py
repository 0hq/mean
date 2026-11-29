#!/usr/bin/env python3
"""Optional, untrusted S-expression assembler for ordinary Mean programs.

The generated claim and proof are checked by the standalone language checker.
It has no dependency on Lean or any other proof system.
"""
import hashlib
import json
from pathlib import Path
import re
import argparse
import importlib.util
import sys

DEFAULT_CHECKER = Path(__file__).resolve().parents[1] / 'mean.py'
CHECKER_API = ('PROP', 'Var', 'App', 'Lam', 'Pi', 'Kernel', 'Budget',
               'Invalid', 'ResourceLimit', 'shift', 'pretty', 'build', 'check_files')


def use_checker(path=DEFAULT_CHECKER):
    """Load the explicitly selected standalone checker, without ambient imports."""
    path = Path(path).resolve()
    if not path.is_file():
        raise ValueError('checker not found: ' + str(path) + '; pass --checker PATH')
    name = '_mean_checker_' + hashlib.sha256(str(path).encode()).hexdigest()[:16]
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise ValueError('cannot load checker: ' + str(path))
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module  # dataclasses resolves the defining module here.
    try:
        spec.loader.exec_module(module)
        api = {name: getattr(module, name) for name in CHECKER_API}
    except (OSError, AttributeError, ImportError) as error:
        raise ValueError('incompatible checker: ' + str(path) + ': ' + str(error)) from error
    globals().update(api)
    return module


def parse(text, max_depth=150):
    tokens = re.findall(r';[^\n]*|"(?:[^"\\]|\\.)*"|[()]|[^\s();]+', text)
    root, stack = [], []
    current = root
    for token in tokens:
        if token.startswith(';'):
            continue
        if token == '(':
            if len(stack) > max_depth:
                raise ResourceLimit('source nesting limit')
            child = []
            current.append(child)
            stack.append(current)
            current = child
        elif token == ')':
            if not stack:
                raise Invalid('unmatched source parenthesis')
            current = stack.pop()
        else:
            current.append(json.loads(token) if token.startswith('"') else token)
    if stack:
        raise Invalid('unclosed source parenthesis')
    return root


class Emitter:
    def __init__(self, max_chars=2_000_000, max_depth=160):
        self.head = 0
        self.parts = []
        self.size = 0
        self.max_chars = max_chars
        self.max_depth = max_depth

    def put(self, value):
        self.size += len(value)
        if self.size > self.max_chars:
            raise ResourceLimit('compiled file size limit')
        self.parts.append(value)

    def emit(self, t, depth=0):
        if depth > self.max_depth:
            raise ResourceLimit('compiler scope depth')
        if t == PROP:
            self.put('+')
        elif t.tag == 'var':
            cell = depth - 1 - t.args[0]
            if not 0 <= cell < depth:
                raise Invalid('compiler encountered an unbound variable')
            delta = (cell - self.head) % depth
            if delta > depth // 2:
                delta -= depth
            self.put('>' * delta if delta >= 0 else '<' * (-delta))
            self.head += delta
            self.put('.')
        elif t.tag in ('lam', 'pi'):
            self.emit(t.args[0], depth)
            self.put('[')
            if t.tag == 'lam' and t.args[1] == Var(0):
                pass  # The specified empty-scope identity shortcut.
            else:
                self.emit(t.args[1], depth + 1)
            self.put(']' if t.tag == 'lam' else ']-')
        elif t.tag == 'app':
            self.emit(t.args[0], depth)
            self.emit(t.args[1], depth)
            self.put(',')
        else:
            raise Invalid('Type and unknown constructors cannot be emitted')

    def text(self):
        return ''.join(self.parts)


class Module:
    def __init__(self, *, steps=2_000_000, seconds=10.0, depth=160, max_chars=2_000_000,
                 defer_theorem_checks=False):
        if min(steps, seconds, depth, max_chars) <= 0:
            raise ValueError('resource budgets must be positive')
        self.steps, self.seconds, self.depth, self.max_chars = steps, seconds, depth, max_chars
        # This only postpones the redundant source-AST check. certificates()
        # still checks every theorem's actual output with the standalone kernel.
        self.defer_theorem_checks = defer_theorem_checks
        self.names = []
        self.context = []
        self.definitions = {}
        self.theorems = []
        self.loaded = set()
        self.loading = set()
        self.expansion_budget = Budget(steps=steps, seconds=max(60, seconds), depth=depth)
        self.expansion_cache = {}

    def kernel(self):
        return Kernel(Budget(steps=self.steps, seconds=self.seconds, depth=self.depth))

    def check(self, proof, claim, kernel=None):
        """Check ordinary output through the unchanged builder and kernel.

        Explicit larger research budgets alter only resource limits. These are
        the same acceptance conditions as the standalone check_files function.
        """
        c = build(claim, max_chars=self.max_chars, max_depth=self.depth)
        if c.term is None:
            raise Invalid('claim built nothing')
        p = build(proof, c.context, max_chars=self.max_chars, max_depth=self.depth)
        if p.open_scopes:
            raise Invalid('proof adds its own axioms')
        if p.term is None:
            raise Invalid('proof built nothing')
        (kernel or self.kernel()).check(p.term, c.term, c.context)
        return c, p

    def term(self, expr, names=None):
        self.expansion_budget.tick()
        names = tuple(self.names) if names is None else names
        if isinstance(expr, str):
            if expr == 'Prop':
                return PROP
            if expr in names:
                return Var(tuple(reversed(names)).index(expr))
            if expr in self.definitions:
                t, old_depth = self.definitions[expr]
                key = (expr, len(names))
                if key not in self.expansion_cache:
                    self.expansion_cache[key] = shift(t, len(names) - old_depth, budget=self.expansion_budget)
                return self.expansion_cache[key]
            raise Invalid('unknown name: ' + expr)
        if not expr:
            raise Invalid('empty expression')
        op = expr[0]
        if op in ('lam', 'forall'):
            if len(expr) != 3 or not isinstance(expr[1], list) or len(expr[1]) != 2:
                raise Invalid('binder syntax: (lam/forall (name type) body)')
            name, annotation = expr[1]
            a = self.term(annotation, names)
            b = self.term(expr[2], names + (name,))
            return Lam(a, b) if op == 'lam' else Pi(a, b)
        if op == '->':
            if len(expr) < 3:
                raise Invalid('arrow requires at least two types')
            a = self.term(expr[1], names)
            b = self.term(expr[2], names) if len(expr) == 3 else self.term(['->'] + expr[2:], names)
            return Pi(a, shift(b, 1))
        if op == 'let':
            if len(expr) != 3 or len(expr[1]) != 3:
                raise Invalid('let syntax: (let (name type value) body)')
            name, annotation, value = expr[1]
            return App(Lam(self.term(annotation, names), self.term(expr[2], names + (name,))),
                       self.term(value, names))
        t = self.term(op, names)
        for a in expr[1:]:
            t = App(t, self.term(a, names))
        return t

    def load(self, path):
        path = Path(path).resolve()
        if path in self.loading:
            raise Invalid('cyclic include: ' + str(path))
        if path in self.loaded:
            return
        self.loading.add(path)
        if path.suffix != '.ls':
            raise Invalid('assembler accepts .ls files only: ' + str(path))
        forms = parse(path.read_text(), max_depth=max(1, self.depth - 10))
        for form in forms:
            if not isinstance(form, list) or not form:
                raise Invalid('expected a top-level declaration')
            kind = form[0]
            if kind == 'include' and len(form) == 2:
                self.load(path.parent / form[1])
                continue
            if kind not in ('axiom', 'def', 'theorem') or len(form) != (3 if kind == 'axiom' else 4):
                raise Invalid('bad declaration: ' + str(form[:2]))
            name = form[1]
            if not isinstance(name, str) or not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.-]*', name):
                raise Invalid('unsafe declaration name')
            if name in self.names or name in self.definitions or name == 'Prop':
                raise Invalid('duplicate/reserved name: ' + name)
            try:
                k = self.kernel()
                context = tuple(self.context)
                annotation = self.term(form[2])
                if kind == 'theorem' and self.defer_theorem_checks:
                    value = self.term(form[3])
                    self.theorems.append((name, annotation, value, context, tuple(self.names)))
                    self.definitions[name] = value, len(context)
                    continue
                s = k.sort(annotation, context)
                if kind == 'axiom':
                    self.names.append(name)
                    self.context.append(annotation)
                    continue
                value = self.term(form[3])
                if kind == 'theorem' and s != PROP:
                    raise Invalid('theorem claim must be a proposition')
                if not k.equal(k.infer(value, context), annotation):
                    raise Invalid('declaration type mismatch')
                if kind == 'theorem':
                    self.theorems.append((name, annotation, value, context, tuple(self.names)))
                self.definitions[name] = value, len(context)
            except Invalid as error:
                raise Invalid(str(path) + ': ' + name + ': ' + str(error)) from error
        self.loading.remove(path)
        self.loaded.add(path)

    def certificates(self):
        result = []
        for name, claim, proof, context, names in self.theorems:
            c = Emitter(max_chars=self.max_chars, max_depth=self.depth)
            for depth, a in enumerate(context):
                c.emit(a, depth)
                c.put('[')
            header = c.text()
            c.emit(claim, len(context))
            p = Emitter(max_chars=self.max_chars, max_depth=self.depth)
            p.emit(proof, len(context))
            claim_code, proof_code = c.text(), p.text()
            # Validate actual output through a separate builder, not compiler ASTs.
            cb, pb = self.check(proof_code, claim_code)
            if cb.context != context or cb.term != claim or pb.term != proof:
                raise Invalid('compiler round-trip mismatch: ' + name)
            result.append({'name': name, 'claim': claim_code, 'proof': proof_code,
                           'header': header, 'statement': pretty(claim, names),
                           'axioms': [{'name': n, 'type': pretty(a, names[:i])}
                                      for i, (n, a) in enumerate(zip(names, context))]})
        return result

    def write(self, output):
        certificates = self.certificates()  # Check everything before writing.
        output = Path(output)
        output.mkdir(parents=True, exist_ok=True)
        manifest = {'format': 'mean-v0', 'conversion': 'beta-only', 'theorems': []}
        for item in certificates:
            record = {k: v for k, v in item.items() if k not in ('claim', 'proof', 'header')}
            for kind in ('claim', 'proof', 'header'):
                data = item[kind] + '\n'
                filename = item['name'] + '.' + kind + '.bl'
                (output / filename).write_text(data)
                record[kind] = {'file': filename, 'characters': len(item[kind]),
                                'sha256': hashlib.sha256(data.encode()).hexdigest()}
            manifest['theorems'].append(record)
        (output / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
        return manifest


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path, help='.ls source; includes resolve relative to it')
    parser.add_argument('--out', type=Path, required=True, help='certificate output directory')
    parser.add_argument('--checker', type=Path, default=DEFAULT_CHECKER,
                        help='standalone mean.py (default: sibling mean repository)')
    parser.add_argument('--defer-theorem-checks', action='store_true',
                        help='check theorem output once, after emission; load() alone does not verify it')
    parser.add_argument('--steps', type=int, default=2_000_000, help='checking work budget')
    parser.add_argument('--seconds', type=float, default=10.0, help='cooperative time budget')
    parser.add_argument('--depth', type=int, default=160, help='nesting, recursion and scope budget')
    args = parser.parse_args(argv)
    if args.steps <= 0 or args.seconds <= 0 or args.depth <= 0:
        parser.error('budgets must be positive')
    if args.depth > 160:  # Resource control only: let Python recursion follow the raised budget.
        sys.setrecursionlimit(max(sys.getrecursionlimit(), 20 * args.depth + 1000))
    try:
        checker = use_checker(args.checker)
    except ValueError as error:
        parser.error(str(error))
    try:
        module = Module(steps=args.steps, seconds=args.seconds, depth=args.depth,
                        defer_theorem_checks=args.defer_theorem_checks)
        module.load(args.source)
        manifest = module.write(args.out)
        print(f"Assembled and checked {len(manifest['theorems'])} claim/proof pairs in {args.out}")
        return 0
    except (checker.Invalid, checker.ResourceLimit, OSError, RecursionError) as error:
        print('assembly failed: ' + str(error), file=sys.stderr)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
