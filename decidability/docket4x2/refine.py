#!/usr/bin/env python3
"""Closed sets and ranks over refined side automata, for the (4, 2) holes.

`utmost rank` reads the tape, for the rank, only through the side automata of
the closed set it found, and for a machine whose closed set is empty those
have one state each. `utmost rank SPEC --refine PATTERN` takes the closed set
over the product of its automata and those of a pattern (`src/pattern.rs`),
with nothing more marked, so the certificate is an ordinary closed set and
rank. This script picks the patterns and lands the results
(`decidability/targets/4x2-neither.md`, section 3).

    refine.py --blocks SPEC              periodic blocks seen in sweeps
    refine.py --search SPEC TLIMIT MAXC CERTS [CONFLICTS]
                                         try the first MAXC patterns until a
                                         rank is found, each within TLIMIT
                                         seconds and CONFLICTS solver
                                         conflicts (so that a loaded machine
                                         finds what an idle one does); one
                                         line out, the certificate appended
                                         to CERTS
    refine.py --emit CERTS PROVED ROOT   split modules of every certificate
                                         under ROOT/Generated/M4N2Refine, the
                                         theorems listed in PROVED, and
                                         ROOT/RefineBatch.lean importing them

The patterns come from the machine's own sweeps: the blocks of period 1 to 4
that repeat three or more times on the tape at the turns of long sweeps, from
the blank tape and from random words (`blocks`), then a standard list. A
pattern `A:[0](u)*` gives the right side an automaton that knows whether the
cells from there to the end are `u^k` and in which phase, and the left side
one that knows whether it is blank; `A:(u)*[0]` the mirror; `A:(v)*[0](w)*`
both. The state and head of the pattern do not matter, since nothing of it is
marked.
"""
import os
import random
import re
import subprocess
import sys
import time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))
UTMOST = os.environ.get('UTMOST', os.path.join(ROOT, 'target', 'release', 'utmost'))


def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(len(row) // 3):
            c = row[3 * s:3 * s + 3]
            T[(q, s)] = None if c[0] == '-' else (int(c[0]), -1 if c[1] == 'L' else 1, ord(c[2]) - 65)
    return T


def primitive(u):
    n = len(u)
    return all(u != u[k:] + u[:k] for k in range(1, n) if n % k == 0)


def collect(T, q, tape, pos, S, cnt):
    lo = hi = pos
    last, d0 = pos, 0
    for _ in range(S):
        a = T[(q, tape.get(pos, 0))]
        if a is None:
            return
        w, d, q2 = a
        if d0 and d != d0 and abs(pos - last) >= 4:
            s = ''.join(str(tape.get(i, 0)) for i in range(lo, hi + 1))
            for p in (1, 2, 3, 4):
                for m in re.finditer(r'([01]{%d})\1{2,}' % p, s):
                    u = m.group(1)
                    if primitive(u) and u != '0' * len(u):
                        cnt[u] += len(m.group(0))
        if d0 and d != d0:
            last = pos
        d0 = d
        tape[pos] = w
        pos += d
        q = q2
        lo, hi = min(lo, pos), max(hi, pos)


def blocks(spec):
    """Periodic blocks on the tape at the turns of long sweeps, commonest
    first, one rotation of each (the commonest)."""
    T = parse(spec)
    random.seed(2)
    cnt = Counter()
    for q in range(4):
        collect(T, q, {}, 0, 3000, cnt)
    for _ in range(20):
        L = 24
        collect(T, random.randrange(4), {i: random.randint(0, 1) for i in range(L)},
                random.randrange(L), 3000, cnt)
    best = {}
    for u, c in cnt.most_common():
        key = min(u[k:] + u[:k] for k in range(len(u)))
        best.setdefault(key, [u, 0])[1] += c
    return [u for u, _ in sorted(best.values(), key=lambda x: -x[1])][:8]


def rots(u):
    return [u[k:] + u[:k] for k in range(len(u))]


def candidates(spec, bl=None):
    """The patterns to try, likeliest first: each of the commonest blocks as
    it was seen, on the right and on the left; then their other rotations;
    then a standard list; then both sides at once."""
    bl = blocks(spec) if bl is None else bl
    out = []
    for u in bl[:3]:
        out += ['A:[0](%s)*' % u, 'A:(%s)*[0]' % u]
    for u in bl[:3]:
        for v in rots(u)[1:]:
            out += ['A:[0](%s)*' % v, 'A:(%s)*[0]' % v]
    for u in ['1', '10', '100', '110']:
        for v in rots(u):
            out += ['A:[0](%s)*' % v, 'A:(%s)*[0]' % v]
    for u in bl[:2]:
        for v in rots(u):
            for w in rots(u):
                out.append('A:(%s)*[0](%s)*' % (v[::-1], w))
    for u in bl[:2]:
        for v in rots(u):
            out += ['A:1*[0](%s)*' % v, 'A:(%s)*[0]1*' % v]
    seen = []
    for c in out:
        if c not in seen:
            seen.append(c)
    return seen


def search(spec, tlimit, maxc, certs, conflicts=None):
    bl = blocks(spec)
    cands = candidates(spec, bl)[:maxc]
    extra = ['--conflicts', str(conflicts)] if conflicts else []
    for i, c in enumerate(cands):
        t0 = time.time()
        r = subprocess.run([UTMOST, 'rank', spec, '--refine', c, '--time-limit', str(tlimit),
                            '--certs-out', certs] + extra, capture_output=True, text=True)
        txt = r.stdout + r.stderr
        if 'rank found and checked' in txt:
            line = [l for l in txt.splitlines() if 'rank found' in l][0]
            return '%s\tOK\t%s\t%d\t%.1f\t%s' % (spec, c, i + 1, time.time() - t0,
                                                 line.split(':', 1)[1].strip())
    return '%s\tNO\t%d tried\t%s' % (spec, len(cands), ' '.join(bl))


def emit(certs, proved, root):
    subprocess.run([UTMOST, 'rank', '4', '2', '--certs', certs, '--split-out', proved,
                    '--lean', 'Generated.M4N2Refine', '--lean-root', root], check=True,
                   stdout=subprocess.DEVNULL)
    mods = [l.split('\t')[3].strip() for l in open(proved) if l.strip() and not l.startswith('#')]
    with open(os.path.join(root, 'RefineBatch.lean'), 'w') as f:
        for m in mods:
            f.write('import %s\n' % m)
        f.write('\n/-!\nRoot of the Lake target `RefineBatch`: the holes of\n'
                '`decidability/data/4x2-refine-certs.txt`, each decided by a closed set and a rank\n'
                '(`Utmost/Rank.lean`), checked in pieces. `decidability/data/4x2-refine-pass.tsv`\n'
                'says where each certificate came from: side automata refined by a pattern, a\n'
                'closed set generalized from runs (`ctl.py`), or the rank search of e20d855.\n'
                'The modules under `Generated/M4N2Refine/` are not in the repository; write them with\n'
                '`python3 decidability/docket4x2/refine.py --emit decidability/data/4x2-refine-certs.txt '
                'decidability/data/4x2-refine-proved.tsv lean`.\n-/\n')
    print('%d modules; root %s' % (len(mods), os.path.join(root, 'RefineBatch.lean')))


if __name__ == '__main__':
    a = sys.argv
    if a[1] == '--blocks':
        print(' '.join(blocks(a[2])))
    elif a[1] == '--search':
        print(search(a[2], a[3], int(a[4]), a[5], a[6] if len(a) > 6 else None), flush=True)
    elif a[1] == '--emit':
        emit(a[2], a[3], a[4])
    else:
        sys.exit(__doc__)
