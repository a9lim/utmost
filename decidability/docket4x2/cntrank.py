#!/usr/bin/env python3
"""Ranks for counters: `utmost rank` over the learnt closed set refined by a pattern that reads
the tape in digits (../targets/4x2-counters.md section 3).

    cntrank.py MACHINES CERTS [LIMIT] [CONFLICTS]
    cntrank.py --emit CERTS PROVED ROOT      split modules of every certificate under
                                             ROOT/Generated/M4N2Counter, the theorems listed
                                             in PROVED, and ROOT/CounterBatch.lean importing them

MACHINES has one machine a line (first column). For each, the patterns of DIGITS are tried in
turn, the digit block on the right of the head and then on the left, anything on the other side,
and the first that gives a rank stops the machine; its certificate is appended to CERTS
(`--certs-out`, the format `utmost rank --certs` reads). One line a machine on stdout: machine,
OK/NO, the pattern, the try, seconds. The binary is $UTMOST, else
this checkout's target/release/utmost.

Digits: a weighted automaton over side automata that see the digits of a counter can carry its
value. `(1.)*` is two-cell digits that start with a 1 (`10` and `11`, as in
`---1LB_1LC0LC_0RD1LB_0RA1RD`); `(10)*` alone lumps a `11` digit with the rest.
"""
import os, sys, subprocess, time

HERE = os.path.dirname(os.path.abspath(__file__))
U = os.environ.get('UTMOST', os.path.join(HERE, '..', '..', 'target', 'release', 'utmost'))
DIGITS = ['1.', '.1', '0.', '.0', '1..', '.1.', '..1', '0..', '..0', '1', '0', '10', '01', '110', '011', '100', '001']


def patterns():
    """The digit block D on the right of the head, then on the left (as is and reversed), then
    on both sides. $DIGITS (comma-separated) replaces the list; $DIGITS_N keeps only the first
    so many blocks (the first two have paid most); $PLACES picks placements from RLlBb (default
    RL, the right and the reversed left)."""
    digits = os.environ['DIGITS'].split(',') if os.environ.get('DIGITS') else DIGITS
    digits = digits[:int(os.environ.get('DIGITS_N', len(digits)))]
    places = os.environ.get('PLACES', 'RL')
    seen = set()
    for d in digits:
        r = d[::-1]
        for c, p in (('R', 'A:.*[.](%s)*' % d), ('L', 'A:(%s)*[.].*' % r), ('l', 'A:(%s)*[.].*' % d),
                     ('B', 'A:(%s)*[.](%s)*' % (r, d)), ('b', 'A:(%s)*[.](%s)*' % (d, d))):
            if c in places and p not in seen:
                seen.add(p)
                yield p


def run(spec, certs, limit, conf):
    t0 = time.time()
    for i, p in enumerate(patterns()):
        args = [U, 'rank', spec, '--refine', p, '--time-limit', str(limit), '--conflicts', conf,
                '--threads', '2', '--certs-out', certs]
        try:
            r = subprocess.run(args, capture_output=True, text=True, timeout=limit + 60)
            text = r.stdout + r.stderr
        except subprocess.TimeoutExpired:
            text = 'timeout'
        if 'rank found and checked' in text:
            return 'OK', p, i, time.time() - t0
    return 'NO', '-', i, time.time() - t0


def emit(certs, proved, root):
    subprocess.run([U, 'rank', '4', '2', '--certs', certs, '--split-out', proved,
                    '--lean', 'Generated.M4N2Counter', '--lean-root', root], check=True,
                   stdout=subprocess.DEVNULL)
    mods = [l.split('\t')[3].strip() for l in open(proved) if l.strip() and not l.startswith('#')]
    with open(os.path.join(root, 'CounterBatch.lean'), 'w') as f:
        for m in mods:
            f.write('import %s\n' % m)
        f.write('\n/-!\nRoot of the Lake target `CounterBatch`: the holes of\n'
                '`decidability/data/4x2-counter-certs.txt`, each decided by a closed set and a rank\n'
                '(`Utmost/Rank.lean`) whose side automata were refined by a pattern that reads the\n'
                'tape in digits (`decidability/targets/4x2-counters.md`), checked in pieces.\n'
                'The modules under `Generated/M4N2Counter/` are not in the repository; write them with\n'
                '`python3 decidability/docket4x2/cntrank.py --emit decidability/data/4x2-counter-certs.txt '
                'decidability/data/4x2-counter-proved.tsv lean`.\n-/\n')
    print('%d modules; root %s' % (len(mods), os.path.join(root, 'CounterBatch.lean')))


if __name__ == '__main__' and sys.argv[1] == '--emit':
    emit(sys.argv[2], sys.argv[3], sys.argv[4])
elif __name__ == '__main__':
    path, certs = sys.argv[1], sys.argv[2]
    limit = int(sys.argv[3]) if len(sys.argv) > 3 else 40
    conf = sys.argv[4] if len(sys.argv) > 4 else '250000'
    for line in open(path):
        if not line.strip() or line.startswith('#'):
            continue
        spec = line.split()[0]
        ok, p, i, t = run(spec, certs, limit, conf)
        print('%s\t%s\t%s\t%d\t%.1f' % (spec, ok, p, i, t), flush=True)
