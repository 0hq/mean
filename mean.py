#!/usr/bin/env python3
"""Mean v0: eight instructions and a beta-only Calculus of Constructions checker.

Python 3.9+, standard library only. No implicit mathematical axioms.
"""
from dataclasses import dataclass
import time


class Invalid(ValueError):
    pass


class ResourceLimit(RuntimeError):
    pass


@dataclass(frozen=True)
class Term:
    tag: str
    args: tuple = ()


PROP = Term('Prop')
TYPE = Term('Type')  # No typing rule for Type; in particular, NOT Type : Type.


def Var(i):
    return Term('var', (i,))


def App(f, a):
    return Term('app', (f, a))


def Lam(a, b):
    return Term('lam', (a, b))


def Pi(a, b):
    return Term('pi', (a, b))


class Budget:
    def __init__(self, steps=2_000_000, seconds=10.0, depth=160):
        self.remaining = steps
        self.deadline = time.monotonic() + seconds
        self.depth = depth
        self.used = 0

    def tick(self, depth=0):
        self.remaining -= 1
        self.used += 1
        if self.remaining < 0 or depth > self.depth:
            raise ResourceLimit('step or nesting limit reached')
        if self.used % 1024 == 0 and time.monotonic() > self.deadline:
            raise ResourceLimit('time limit reached')


def shift(t, amount, cutoff=0, budget=None, depth=0):
    if budget:
        budget.tick(depth)
    if amount == 0:
        return t
    if t.tag == 'var':
        i = t.args[0]
        j = i + amount if i >= cutoff else i
        if j < 0:
            raise Invalid('variable escaped its scope')
        return Var(j)
    if t.tag in ('Prop', 'Type'):
        return t
    a, b = t.args
    return Term(t.tag, (shift(a, amount, cutoff, budget, depth + 1),
                       shift(b, amount, cutoff + (t.tag in ('lam', 'pi')),
                             budget, depth + 1)))


def substitute(t, value, budget, level=0, depth=0):
    """Remove a binder, substituting value for its bound variable."""
    budget.tick(depth)
    if t.tag == 'var':
        i = t.args[0]
        if i == level:
            return shift(value, level, budget=budget)
        return Var(i - 1) if i > level else t
    if t.tag in ('Prop', 'Type'):
        return t
    a, b = t.args
    return Term(t.tag, (substitute(a, value, budget, level, depth + 1),
                       substitute(b, value, budget,
                                  level + (t.tag in ('lam', 'pi')), depth + 1)))


class Kernel:
    def __init__(self, budget=None):
        self.budget = budget or Budget()

    def whnf(self, t, depth=0):
        """Use only on expressions known well-typed by the typing algorithm."""
        while True:
            self.budget.tick(depth)
            if t.tag != 'app':
                return t
            f, a = t.args
            f = self.whnf(f, depth + 1)
            if f.tag != 'lam':
                return App(f, a)
            t = substitute(f.args[1], a, self.budget)

    def equal(self, a, b, depth=0):
        self.budget.tick(depth)
        # Short circuit without expanding equal shared syntax.
        if a == b:
            return True
        a, b = self.whnf(a, depth), self.whnf(b, depth)
        if a.tag != b.tag:
            return False
        if a.tag in ('Prop', 'Type', 'var'):
            return a == b
        return all(self.equal(x, y, depth + 1) for x, y in zip(a.args, b.args))

    def sort(self, t, context=(), depth=0):
        s = self.whnf(self.infer(t, context, depth + 1), depth + 1)
        if s not in (PROP, TYPE):
            raise Invalid('binder/axiom annotation is not a type')
        return s

    def validate_context(self, context):
        for i, a in enumerate(context):
            self.sort(a, context[:i])

    def infer(self, t, context=(), depth=0):
        self.budget.tick(depth)
        if t == PROP:
            return TYPE
        if t == TYPE:
            raise Invalid('Type has no type')
        if t.tag == 'var':
            i = t.args[0]
            if i < 0 or i >= len(context):
                raise Invalid('unbound variable')
            return shift(context[-1 - i], i + 1, budget=self.budget)
        if t.tag == 'pi':
            a, b = t.args
            self.sort(a, context, depth + 1)
            return self.sort(b, context + (a,), depth + 1)
        if t.tag == 'lam':
            a, b = t.args
            self.sort(a, context, depth + 1)
            bt = self.infer(b, context + (a,), depth + 1)
            result = Pi(a, bt)
            self.sort(result, context, depth + 1)
            return result
        if t.tag == 'app':
            f, a = t.args
            ft = self.whnf(self.infer(f, context, depth + 1), depth + 1)
            if ft.tag != 'pi':
                raise Invalid('application of a non-function')
            at = self.infer(a, context, depth + 1)
            if not self.equal(at, ft.args[0], depth + 1):
                raise Invalid('function argument has the wrong type')
            return substitute(ft.args[1], a, self.budget)
        raise Invalid('unknown term constructor')

    def check(self, term, claim, context=()):
        self.validate_context(context)
        s = self.sort(claim, context)
        if s != PROP:
            raise Invalid('claim is a type/kind, not a proposition')
        inferred = self.infer(term, context)
        if not self.equal(inferred, claim):
            error = Invalid('proof establishes a different statement')
            error.proves = inferred  # Reported to the user; never accepted.
            raise error
        return inferred


def pretty(t, names=(), depth=0):
    if depth > 100:
        return '…'
    if t.tag in ('Prop', 'Type'):
        return t.tag
    if t.tag == 'var':
        i = t.args[0]
        return names[-1 - i] if i < len(names) else '@' + str(i)
    a, b = t.args
    if t.tag == 'app':
        return '(' + pretty(a, names, depth + 1) + ' ' + pretty(b, names, depth + 1) + ')'
    name = 'x' + str(len(names))
    op = 'fun' if t.tag == 'lam' else 'forall'
    sep = ' => ' if t.tag == 'lam' else ', '
    return '(' + op + ' ' + name + ' : ' + pretty(a, names, depth + 1) + sep + pretty(b, names + (name,), depth + 1) + ')'


@dataclass
class Build:
    term: object
    context: tuple
    open_scopes: int
    head: int


def build(source, initial_context=(), max_chars=2_000_000, max_depth=160):
    """Execute the eight instructions to construct syntax, without evaluating it."""
    if len(source) > max_chars:
        raise ResourceLimit('source size limit reached')
    pairs, openings = {}, []
    for i, ch in enumerate(source):
        if ch == '[':
            openings.append(i)
        elif ch == ']' and openings:
            pairs[openings.pop()] = i
    tape, stack, frames = list(initial_context), [], []
    head = i = 0
    while i < len(source):
        ch = source[i]
        i += 1
        if ch == '+':
            stack.append(PROP)
        elif ch == '>':
            head += 1
        elif ch == '<':
            head -= 1
        elif ch == '.':
            if tape:
                stack.append(Var(len(tape) - 1 - head % len(tape)))
        elif ch == '[':
            if not stack:
                i = pairs.get(i - 1, len(source) - 1) + 1
                continue
            if len(tape) >= max_depth:
                raise ResourceLimit('scope depth limit reached')
            a = stack.pop()
            frames.append((stack, a))
            tape.append(a)
            stack = []
        elif ch == ']':
            if frames:
                body = stack[-1] if stack else Var(0)
                stack, a = frames.pop()
                tape.pop()
                stack.append(Lam(a, body))
        elif ch == '-':
            if stack and stack[-1].tag == 'lam':
                stack[-1] = Pi(*stack[-1].args)
        elif ch == ',':
            if len(stack) >= 2:
                a, f = stack.pop(), stack.pop()
                stack.append(App(f, a))
    return Build(stack[-1] if stack else None, tuple(tape), len(frames), head)


def check_files(proof, claim, kernel):
    c = build(claim)
    if c.term is None:
        raise Invalid('claim built nothing')
    p = build(proof, c.context)
    if p.open_scopes:
        raise Invalid('proof adds its own axioms')
    if p.term is None:
        raise Invalid('proof built nothing')
    kernel.check(p.term, c.term, c.context)
    return c, p


def main(argv=None):
    import argparse
    import json
    import math
    import sys

    parser = argparse.ArgumentParser(
        description="Check a Mean proof under the claim's explicit assumptions.",
        usage='%(prog)s [options] CLAIM PROOF')
    parser.add_argument('claim', metavar='CLAIM', help='claim file (what is proved)')
    parser.add_argument('proof', metavar='PROOF', help='proof file')
    parser.add_argument('--steps', type=int, default=2_000_000, help='checking work budget')
    parser.add_argument('--seconds', type=float, default=10.0, help='cooperative time budget')
    parser.add_argument('--depth', type=int, default=160, help='checking recursion depth budget')
    args = parser.parse_args(argv)
    if args.steps <= 0 or args.depth <= 0 or not math.isfinite(args.seconds) or args.seconds <= 0:
        parser.error('budgets must be positive and seconds must be finite')
    if args.depth > 10_000:
        parser.error('--depth is limited to 10000 to keep Python within its stack')
    if args.depth > 160:  # Resource control only: let Python recursion follow the raised budget.
        sys.setrecursionlimit(max(sys.getrecursionlimit(), 20 * args.depth + 1000))

    def read(path):
        with open(path, encoding='utf-8') as stream:
            data = stream.read(2_000_001)
        if len(data) > 2_000_000:
            raise ResourceLimit('source size limit reached')
        return data

    report = {'assuming': []}
    stage = 'claim'
    try:
        claim = build(read(args.claim))
        report['assuming'] = [pretty(a, tuple('x' + str(j) for j in range(i)))
                              for i, a in enumerate(claim.context)]
        if claim.term is None:
            raise Invalid('claim built nothing')
        kernel = Kernel(Budget(args.steps, args.seconds, args.depth))
        names = tuple('x' + str(i) for i in range(len(claim.context)))
        report['claim'] = pretty(claim.term, names)
        kernel.validate_context(claim.context)
        if kernel.sort(claim.term, claim.context) != PROP:
            raise Invalid('claim is a type/kind, not a proposition')
        stage = 'proof'
        proof = build(read(args.proof), claim.context)
        if proof.open_scopes:
            raise Invalid('proof adds its own axioms')
        if proof.term is None:
            raise Invalid('proof built nothing')
        kernel.check(proof.term, claim.term, claim.context)
        report['status'] = 'proved'
        code = 0
    except (ResourceLimit, RecursionError, MemoryError) as error:
        report.update(status='inconclusive', reason=str(error))
        code = 2
    except (Invalid, OSError, ValueError) as error:
        report.update(status='not proved', reason=str(error))
        if stage == 'claim' and isinstance(error, Invalid):
            report['hint'] = 'the first file must be the claim and the second the proof; are they swapped?'
        if getattr(error, 'proves', None) is not None:
            report['proof_proves'] = pretty(error.proves, names)
        code = 1
    print(json.dumps(report))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
