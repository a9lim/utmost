#!/usr/bin/env python3
"""walkpat.py: ranks over side automata that count the runs a walk reads
(decidability/targets/4x2-walks.md, section 6).

The A sides of the (4, 2) holes are walks over blanks whose fate hangs on a residue of the run
lengths next to the head, such as `(a + 3j) mod 6` for `C: 0^a (10)^j 1 ...`. A rank
(`Utmost/Rank.lean`) sees such a residue when its side automata do, and `utmost rank --refine`
puts it there: the product with the automata of a pattern whose half-tape language is a
suffix test of that shape.

walkpat.py --shapes LIST > SHAPES
    LIST has lines `group machine side` (side L: visits go left as written; R: mirrored). For
    each, run real walks over blanks (300 random words of 24 cells, a random right-entered state,
    up to 40 walk steps, seed 1) and count the shapes `X^a B^j Z` (a run of X, at least two
    blocks B, then Z) the words take next to the head after each step. Output: the line, the
    three most common shapes, and four refine patterns from the two most common,
    `(X^M)*(BB)*Z.*` nearest cell first, M = 6 and 4 (the run mod M, the blocks mod 2), mirrored
    into tape order for L sides.
walkpat.py --search SHAPES OUTDIR TAG PROCS LIMIT
    For each machine of SHAPES, `utmost rank SPEC --refine PATTERN` with its patterns in turn
    (ordinary search, LIMIT seconds each, nice 12), stopping at the first rank; a pattern
    `P && Q` refines by both. Certificates go
    to OUTDIR/certs-TAG.txt (the format `--certs` reads), a line a machine to OUTDIR/log-TAG.tsv
    (machine, OK/NO, pattern, try, seconds, class transitions left at the last try), then DONE.
walkpat.py --emit CERTS PROVED ROOT
    Split modules of every certificate under ROOT/Generated/M4N2WalkA, the theorems listed in
    PROVED, and ROOT/WalkABatch.lean importing them (Lake target `WalkABatch`).

UTMOST in the environment names the binary (default target/release/utmost of this checkout).
"""
import os
import random
import re
import subprocess
import sys
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed

U = os.environ.get('UTMOST', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..',
                                          'target', 'release', 'utmost'))

BLOCKS = ['10', '01', '110', '100', '011', '001', '1', '0', '1110', '1000', '1100']


def parse(spec, mirror):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(len(row) // 3):
            c = row[3 * s:3 * s + 3]
            if c[0] == '-':
                T[(q, s)] = None
            else:
                d = -1 if c[1] == 'L' else 1
                T[(q, s)] = (int(c[0]), -d if mirror else d, ord(c[2]) - 65)
    return T


def step(T, q, L, cap):
    """One walk step: the head on a blank at 0, the word L (nearest cell first) at -1, -2, ...,
    blanks to the right; run until the head first reaches +1. Returns (q', L') or None for a
    halt or a run past the cap or far below the word."""
    tape = {-(i + 1): x for i, x in enumerate(L) if x}
    pos = t = 0
    while True:
        a = T[(q, tape.get(pos, 0))]
        if a is None:
            return None
        w, d, q = a
        if w:
            tape[pos] = w
        else:
            tape.pop(pos, None)
        pos += d
        t += 1
        if pos == 1:
            lo = min(list(tape) + [0])
            L2 = [tape.get(-i, 0) for i in range(-lo + 1)]
            while L2 and L2[-1] == 0:
                L2.pop()
            return q, L2
        if t > cap or pos < -(len(L) + 200):
            return None


def shapes_of(L):
    out = []
    if not L:
        return out
    X = L[0]
    a = 0
    while a < len(L) and L[a] == X:
        a += 1
    for B in BLOCKS:
        b = [int(c) for c in B]
        if len(b) > 1 and all(c == X for c in b):
            continue
        j, i = 0, a
        while L[i:i + len(b)] == b:
            j += 1
            i += len(b)
        if j >= 2:
            out.append((X, B, L[i] if i < len(L) else 0))
    return out


def survey(spec, side, n=300, ln=24, steps=40, seed=1):
    random.seed(seed)
    T = parse(spec, side == 'R')
    rent = sorted({a[2] for a in T.values() if a and a[1] == 1})
    c = Counter()
    for _ in range(n):
        q = random.choice(rent)
        L = [random.randint(0, 1) for _ in range(ln)]
        for _ in range(steps):
            r = step(T, q, L, 20000)
            if r is None:
                break
            q, L = r
            for sh in shapes_of(L):
                c[sh] += 1
    return c


def pattern(side, X, M, B, Z):
    if side == 'R':
        return 'A:.*[0](%s)*(%s)*%d.*' % (str(X) * M, B * 2, Z)
    return 'A:.*%d(%s)*(%s)*[0].*' % (Z, B[::-1] * 2, str(X) * M)


def shapes_main(lst):
    for line in open(lst):
        p = line.split()
        if len(p) < 3 or p[0].startswith('#'):
            continue
        g, spec, side = p[:3]
        top = survey(spec, side).most_common(3)
        pats = [pattern(side, X, M, B, Z) for (X, B, Z), _ in top[:2] for M in (6, 4)]
        print('\t'.join([g, spec, side, ' '.join('%d%s%d:%d' % (k[0], k[1], k[2], v)
                                                for k, v in top)] + pats), flush=True)


def one(spec, pats, outdir, tag, limit):
    t0 = time.time()
    last = '?'
    for i, pat in enumerate(pats):
        args = ['nice', '-n', '12', U, 'rank', spec, '--time-limit', str(limit),
                '--certs-out', os.path.join(outdir, 'certs-%s.txt' % tag)]
        for q in pat.split(' && '):
            args += ['--refine', q]
        try:
            r = subprocess.run(args, capture_output=True, text=True, timeout=limit * 4 + 60)
            text = r.stdout + r.stderr
        except subprocess.TimeoutExpired:
            text = 'timeout'
        if 'rank found and checked' in text:
            return '%s\tOK\t%s\t%d\t%.1f\t0' % (spec, pat, i, time.time() - t0)
        m = re.search(r'(\d+) class transitions are left', text)
        last = m.group(1) if m else '?'
    return '%s\tNO\t-\t%d\t%.1f\t%s' % (spec, len(pats), time.time() - t0, last)


def search_main(shapes, outdir, tag, procs, limit):
    jobs = []
    for l in open(shapes):
        p = l.rstrip('\n').split('\t')
        if len(p) >= 5:
            jobs.append((p[1], p[4:]))
    with ThreadPoolExecutor(procs) as ex, open(os.path.join(outdir, 'log-%s.tsv' % tag), 'a') as f:
        futs = [ex.submit(one, s, pats, outdir, tag, limit) for s, pats in jobs]
        for fu in as_completed(futs):
            f.write(fu.result() + '\n')
            f.flush()
        f.write('DONE\n')


def emit(certs, proved, root):
    subprocess.run([U, 'rank', '4', '2', '--certs', certs, '--split-out', proved,
                    '--lean', 'Generated.M4N2WalkA', '--lean-root', root], check=True,
                   stdout=subprocess.DEVNULL)
    mods = [l.split('\t')[3].strip() for l in open(proved) if l.strip() and not l.startswith('#')]
    with open(os.path.join(root, 'WalkABatch.lean'), 'w') as f:
        for m in mods:
            f.write('import %s\n' % m)
        f.write('\n/-!\nRoot of the Lake target `WalkABatch`: the holes of\n'
                '`decidability/data/4x2-walka-certs.txt`, each decided by a closed set and a rank\n'
                '(`Utmost/Rank.lean`), checked in pieces. The side automata were refined by a pattern\n'
                'that counts the runs next to the head that a walk over blanks reads, the run mod 6\n'
                'or 4 and the blocks after it mod 2 (`decidability/targets/4x2-walks.md` section 6).\n'
                'The modules under `Generated/M4N2WalkA/` are not in the repository; write them with\n'
                '`python3 decidability/docket4x2/walkpat.py --emit decidability/data/4x2-walka-certs.txt '
                'decidability/data/4x2-walka-proved.tsv lean`.\n-/\n')
    print('%d modules; root %s' % (len(mods), os.path.join(root, 'WalkABatch.lean')))


def main():
    if sys.argv[1] == '--shapes':
        shapes_main(sys.argv[2])
    elif sys.argv[1] == '--search':
        search_main(sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5]), int(sys.argv[6]))
    elif sys.argv[1] == '--emit':
        emit(sys.argv[2], sys.argv[3], sys.argv[4])
    else:
        sys.exit(__doc__)


if __name__ == '__main__':
    main()
