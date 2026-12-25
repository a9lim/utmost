"""Look for halting that depends on the arithmetic of one unary number.

  python3 unary.py SPEC [NMAX] [CAP]     one machine
  python3 unary.py all  [NMAX] [CAP]     the 49 open machines

For every state q, head symbol s and each of the shapes

    q: 1^n [s]      q: [s] 1^n      q: 1^n 0 [s]      q: [s] 0 1^n
    q: (10)^n [s]   q: (10)^n 1 [s] q: [s] (01)^n     q: [s] 1 (01)^n

the run is followed for n = 1..NMAX.  A family is reported when the cells
touched by its halting runs are not bounded by a fixed multiple of n: that is
the signature of a loop that multiplies the block with nothing else on the
tape to consume.  Reported with the family: which n halt, and the n whose runs
touched the most cells.
"""
import csv
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'data', '4x2_open_span10_search_partial.tsv')
SHAPES = [('1^n[s]', lambda n, s: ('1' * n + str(s), n)),
          ('[s]1^n', lambda n, s: (str(s) + '1' * n, 0)),
          ('1^n0[s]', lambda n, s: ('1' * n + '0' + str(s), n + 1)),
          ('[s]01^n', lambda n, s: (str(s) + '0' + '1' * n, 0)),
          ('(10)^n[s]', lambda n, s: ('10' * n + str(s), 2 * n)),
          ('(10)^n1[s]', lambda n, s: ('10' * n + '1' + str(s), 2 * n + 1)),
          ('[s](01)^n', lambda n, s: (str(s) + '01' * n, 0)),
          ('[s]1(01)^n', lambda n, s: (str(s) + '1' + '01' * n, 0))]


def run(spec, nmax, cap):
    lines, keys = [], []
    for q in range(4):
        for s in range(2):
            for name, f in SHAPES:
                for n in range(1, nmax + 1):
                    cells, h = f(n, s)
                    lines.append('%d %d %s %d\n' % (q, h, cells, cap))
                    keys.append((q, s, name, n))
    exe = os.path.join(HERE, 'brute')
    if not os.path.exists(exe):
        subprocess.run(['cc', '-O2', '-o', exe, os.path.join(HERE, 'brute.c')], check=True)
    out = subprocess.run([exe, spec, 'span'], input=''.join(lines),
                         capture_output=True, text=True).stdout.split('\n')
    fam = {}
    for k, line in zip(keys, out):
        t, sp = line.split()
        fam.setdefault(k[:3], []).append((k[3], int(t), int(sp)))
    return fam


def report(spec, nmax, cap):
    hits = []
    for (q, s, name), rows in sorted(run(spec, nmax, cap).items()):
        halts = [(n, t, sp) for n, t, sp in rows if t >= 0]
        if not halts:
            continue
        worst = sorted(halts, key=lambda r: -r[2] / (r[0] + 8))[:4]
        if worst[0][2] > 5 * (worst[0][0] + 8):
            hits.append('  %c:%s  halting n: %d of %d; most cells touched at n=%s' % (
                65 + q, name.replace('s', str(s)), len(halts), nmax,
                ', '.join('%d (%d cells, %d steps)' % (n, sp, t) for n, t, sp in worst)))
    return hits


def main():
    nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 64
    cap = int(sys.argv[3]) if len(sys.argv) > 3 else 300000
    if sys.argv[1] == 'all':
        specs = [r['machine'] for r in csv.DictReader(open(DATA), delimiter='\t') if r['status'] == 'open']
    else:
        specs = [sys.argv[1]]
    for i, spec in enumerate(specs, 1):
        hits = report(spec, nmax, cap)
        print('#%d %s: %s' % (i, spec, 'nothing' if not hits else ''))
        for h in hits:
            print(h)


if __name__ == '__main__':
    main()
