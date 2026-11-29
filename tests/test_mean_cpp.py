#!/usr/bin/env python3
"""CLI differential and boundary tests; pass the C++ binary as argv[1]."""
import json
from collections import Counter
import pathlib
import random
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
CPP = str(pathlib.Path(sys.argv[1]).resolve())
PYTHON = [sys.executable, str(ROOT / 'mean.py')]
OUTCOMES = Counter()


def run(command, claim, proof, *options):
    result = subprocess.run(
        [*command, str(claim), str(proof), *options],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=30)
    try:
        data = json.loads(result.stdout)
    except Exception as error:
        raise AssertionError((command, result.returncode, result.stdout,
                              result.stderr)) from error
    assert result.returncode in (0, 1, 2), result
    statuses = {0: 'proved', 1: 'not proved', 2: 'inconclusive'}
    assert data['status'] == statuses[result.returncode]
    return result.returncode, data


def compare(claim, proof, *options):
    expected = run(PYTHON, claim, proof, *options)
    actual = run([CPP], claim, proof, *options)
    OUTCOMES[(expected[0], actual[0])] += 1
    # Resource accounting may differ without changing the judgment.
    if 2 not in (expected[0], actual[0]):
        assert actual == expected, (claim.read_bytes(), proof.read_bytes(),
                                    expected, actual)
    return expected, actual


def main():
    for claim in sorted((ROOT / 'examples').glob('*.claim.bl')):
        proof = claim.with_name(claim.name.replace('.claim.bl', '.proof.bl'))
        opts = (('--depth', '300', '--steps', '10000000')
                if claim.name.startswith('fermat.') else ())
        assert compare(claim, proof, *opts)[1][0] == 0
        compare(proof, claim, *opts)

    # Check the boundary between insufficient and sufficient work/depth too;
    # record any resource-accounting differences separately from verdicts.
    for name in ('identity', 'assumption', 'one-plus-one', 'cantor'):
        claim = ROOT / 'examples' / (name + '.claim.bl')
        proof = ROOT / 'examples' / (name + '.proof.bl')
        for steps in (1, 10, 50, 100, 500, 2000, 10000):
            compare(claim, proof, '--steps', str(steps))
        for depth in (1, 5, 10, 30, 100):
            compare(claim, proof, '--depth', str(depth))

    names = ('identity', 'assumption', 'false-assumption',
             'one-plus-one', 'two-plus-two', 'cantor')
    wrong_statement_seen = False
    for claim_name in names:
        for proof_name in names:
            claim = ROOT / 'examples' / (claim_name + '.claim.bl')
            proof = ROOT / 'examples' / (proof_name + '.proof.bl')
            _, actual = compare(claim, proof)
            wrong_statement_seen |= 'proof_proves' in actual[1]
    assert wrong_statement_seen

    with tempfile.TemporaryDirectory() as directory:
        claim = pathlib.Path(directory) / 'claim'
        proof = pathlib.Path(directory) / 'proof'
        fixed = [
            ('', ''), ('+', ''), ('+[.[.]-]-', ''),
            ('+[.[.]-]-', '+['), ('[+[]', '+'),
            ('+[.[.]-]-', '+[.[]]'), ('+[<.[.]-]-', '+[<.[]]'),
            ('+[..,]+[..,],', '+'), ('+[,', '+'),
        ]
        for c, p in fixed:
            claim.write_text(c)
            proof.write_text(p)
            compare(claim, proof)
        random.seed(458932)
        for _ in range(2000):
            claim.write_text(''.join(random.choices(
                '+-<>[].,xyz', k=random.randrange(120))))
            proof.write_text(''.join(random.choices(
                '+-<>[].,xyz', k=random.randrange(120))))
            compare(claim, proof)
        # Keep the claim typable so random proof programs exercise inference,
        # not just early rejection of random claims.
        claim.write_text('+[.[.]-]-')
        for _ in range(300):
            proof.write_text(''.join(random.choices(
                '+-<>[].,', k=random.randrange(100))))
            compare(claim, proof)

        # Mutate programs that are known to reach the kernel, including ones
        # with assumptions and dependent binders. Mutate claim and proof in
        # separate trials so that many proof trials retain a valid claim.
        examples = ROOT / 'examples'
        corpus = []
        for name in ('identity', 'assumption', 'false-assumption',
                     'one-plus-one', 'two-plus-two', 'cantor'):
            corpus.append(((examples / (name + '.claim.bl')).read_text(),
                           (examples / (name + '.proof.bl')).read_text()))
        alphabet = '+-<>[].,'
        for trial in range(900):
            original_claim, original_proof = random.choice(corpus)
            source = original_claim if trial % 3 == 0 else original_proof
            for _ in range(random.randint(1, 4)):
                position = random.randrange(len(source) + 1)
                operation = random.randrange(3)
                if operation == 0 or not source:
                    source = (source[:position] + random.choice(alphabet) +
                              source[position:])
                elif operation == 1 and position < len(source):
                    source = source[:position] + source[position + 1:]
                elif position < len(source):
                    source = (source[:position] + random.choice(alphabet) +
                              source[position + 1:])
            claim.write_text(source if trial % 3 == 0 else original_claim)
            proof.write_text(original_proof if trial % 3 == 0 else source)
            compare(claim, proof)

        proof.write_text('+[.[]]')
        claim.write_text('+' + '+,' * 500000)
        assert run([CPP], claim, proof)[0] == 2
        assert run([CPP], claim, proof, '--depth', '10000')[0] == 2
        claim.write_text('+[' * 161 + '.')
        assert run([CPP], claim, proof)[0] == 2
        tree = '+'
        for _ in range(19):
            tree = tree + tree + ','
        claim.write_text(tree)
        code, report = run([CPP], claim, proof)
        assert code == 2 and report['reason'] == 'output size limit reached'
        claim.write_text('+[.[.]-]-')
        proof.write_text('+[..,]+[..,],')
        assert compare(claim, proof)[1][0] == 1
        proof.write_text('+[.[]]')
        claim.write_bytes(b'\xff')
        assert run([CPP], claim, proof)[0] == 1
        invalid_utf8 = (b'\xe2\x82', b'\xed\xa0\x80',
                        b'\xf4\x90\x80\x80', b'\xc2+')
        for invalid in invalid_utf8:
            claim.write_bytes(invalid)
            assert run([CPP], claim, proof)[0] == 1
        missing = pathlib.Path(directory) / '存在しない.bl'
        code, report = run([CPP], missing, proof)
        assert code == 1 and str(missing) in report['reason']
        claim.write_bytes(b'\r\n' * 1000000 + b'+[.[.]-]-')
        compare(claim, proof)
        claim.write_bytes(('あ' * 2000000).encode())
        assert run([CPP], claim, proof)[0] == 1
        claim.write_bytes(b' ' * 2000000)
        assert run([CPP], claim, proof)[0] == 1
        claim.write_bytes(b' ' * 2000001)
        assert run([CPP], claim, proof)[0] == 2
        claim.write_text('+[.[.]-]-')
        for value in ('0', '-1', '18446744073709551616',
                      '999999999999999999999999999'):
            result = subprocess.run(
                [CPP, str(claim), str(proof), '--steps', value],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            assert result.returncode == 2
        assert run([CPP], claim, proof, '--steps',
                   '18446744073709551615')[0] == 0
        assert run([CPP], claim, proof, '--depth', '10000')[0] == 0
        invalid_depth = subprocess.run(
            [CPP, str(claim), str(proof), '--depth', '10001'],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        assert invalid_depth.returncode == 2
    print('examples, 3200 differential cases and resource boundaries passed')
    print('differential outcomes (Python exit, C++ exit):',
          dict(sorted(OUTCOMES.items())))


if __name__ == '__main__':
    main()
