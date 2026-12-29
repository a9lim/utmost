#!/usr/bin/env python3
"""bdom.py: sweep ranks over side automata that read the tape in alternating stretches
(decidability/targets/4x2-bounce.md).

    bdom.py sides VARIANT                   print a side automaton (UTMOST_RANK_SIDES format)
    bdom.py search LIST OUTDIR TAG PROCS LIMIT VARIANT...
    bdom.py --emit CERTS PROVED ROOT        Generated/M4N2Bounce/ and ROOT/BounceBatch.lean

**The side automaton.** In `t_i = c_i xor (i mod 2)` an alternating stretch of the tape is a
run of constant `t` (a domain) and a wall, two equal neighbours, is a change of `t`. A
bouncer of the `(10)^k` kind is one domain between two blank seas; its right sweeps flip a
domain and pass through it, its left sweeps read one, and what each does at the end depends
on the parity of the domain and the length of the next (4x2-bounce.md section 3). The
automaton reads a half-tape from its far end towards the head and keeps the last cell, the
current stretch's length (exact up to E, then its parity), the K - 1 stretches before it
(the same classes, `B` for blank beyond), and with `flag` whether a wall lies further out.
State 0 is the blank half-tape. The same automaton serves both sides.

**search** runs `utmost rank SPEC --sweep` with `UTMOST_RANK_SIDES` set to each variant in
turn (a variant is `K.E` or `K.E.f`, as `1.3.f`, or `bU.K.E[.f]` for the stretches of
`U U U ...`, as `b1101.1.3.f`), LIMIT seconds each, two threads, at nice
12, stopping at the first rank (more `utmost rank` flags in `BDOM_ARGS`, as `--first-conflicts
400000`). Certificates go to OUTDIR/certs-TAG.txt (the `--certs`
format, which re-checks them with the strict `rank::check`), one line a machine to
OUTDIR/log-TAG.tsv: machine, OK/NO, the variant, tries, seconds, transitions left at the
last try.

**--emit** writes the split modules of every certificate under ROOT/Generated/M4N2Bounce,
the theorems to PROVED, and ROOT/BounceBatch.lean importing them (Lake target
`BounceBatch`).
"""
import os
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed

U = os.environ.get('UTMOST', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..',
                                          'target', 'release', 'utmost'))


def sides(K, E, flag):
    """The automaton as (states, transitions): transitions[a * 2 + x] for symbol x."""
    def inc(c):
        if c < E:
            return c + 1
        if c == E:
            return E + 1
        return E + 1 + (1 - (c - E - 1))
    start = None
    idx = {start: 0}
    order = [start]
    d = []
    i = 0
    while i < len(order):
        st = order[i]
        for x in (0, 1):
            if st is None:
                nxt = None if x == 0 else (1, 1, ('B',) * (K - 1), False)
            else:
                last, cur, prev, fl = st
                if x != last:
                    nxt = (x, inc(cur), prev, fl)
                else:
                    lost = prev[0] if K > 1 else cur
                    np = (prev[1:] + (cur,)) if K > 1 else ()
                    nxt = (x, 1, np, bool(flag and (fl or lost != 'B')))
            if nxt not in idx:
                idx[nxt] = len(order)
                order.append(nxt)
            d.append(idx[nxt])
        i += 1
    return len(order), d


def block_sides(u, K, E, flag):
    """The same with stretches that are factors of u u u ...: the phases of u a stretch is
    consistent with (a subset construction, as gsides.block_side), its length exact up to E
    then mod len(u), the K - 1 stretches before it, and with flag whether more lie beyond.
    A cell that no phase allows starts a new stretch. With u = '10' it is `sides`."""
    p = len(u)
    allp = frozenset(range(p))

    def adv(ph, x):
        return frozenset((o + 1) % p for o in ph if int(u[o]) == x)

    def inc(c):
        return c + 1 if c <= E else E + 1 + (c - E) % p
    start = None
    idx = {start: 0}
    order = [start]
    d = []
    i = 0
    while i < len(order):
        st = order[i]
        for x in (0, 1):
            if st is None:
                nxt = None if x == 0 else (adv(allp, x), 1, ('B',) * (K - 1), False)
            else:
                ph, cur, prev, fl = st
                nph = adv(ph, x)
                if nph:
                    nxt = (nph, inc(cur), prev, fl)
                else:
                    lost = prev[0] if K > 1 else cur
                    np = (prev[1:] + (cur,)) if K > 1 else ()
                    nxt = (adv(allp, x), 1, np, bool(flag and (fl or lost != 'B')))
            if nxt not in idx:
                idx[nxt] = len(order)
                order.append(nxt)
            d.append(idx[nxt])
        i += 1
    return len(order), d


def sides_line(K, E, flag, u=None):
    k, d = block_sides(u, K, E, flag) if u else sides(K, E, flag)
    s = ','.join(map(str, d))
    return '%d\t%d\t%s\t%s\n' % (k, k, s, s)


def variant(v):
    """`K.E[.f]`, or `bU.K.E[.f]` for stretches of U U U ..."""
    p = v.split('.')
    u = None
    if p[0].startswith('b'):
        u = p[0][1:]
        p = p[1:]
    return int(p[0]), int(p[1]), len(p) > 2, u


def one(spec, outdir, tag, limit, variants):
    t0 = time.time()
    last = ''
    for i, v in enumerate(variants):
        K, E, flag, u = variant(v)
        with tempfile.NamedTemporaryFile('w', suffix='.sides', delete=False) as f:
            f.write(sides_line(K, E, flag, u))
            path = f.name
        env = dict(os.environ, UTMOST_RANK_SIDES=path)
        args = ['nice', '-n', '12', U, 'rank', spec, '--sweep', '--time-limit', str(limit),
                '--threads', '2', '--certs-out', os.path.join(outdir, 'certs-%s.txt' % tag)]
        args += os.environ.get('BDOM_ARGS', '').split()
        try:
            r = subprocess.run(args, capture_output=True, text=True, timeout=limit * 4 + 60,
                               env=env)
            text = r.stdout + r.stderr
        except subprocess.TimeoutExpired:
            text = 'timeout'
        os.unlink(path)
        if 'rank found and checked' in text:
            return '%s\tOK\t%s\t%d\t%.1f\t0' % (spec, v, i + 1, time.time() - t0)
        m = re.search(r'(\d+) class transitions are left', text)
        last = m.group(1) if m else '?'
    return '%s\tNO\t-\t%d\t%.1f\t%s' % (spec, len(variants), time.time() - t0, last)


def emit(certs, proved, root):
    subprocess.run([U, 'rank', '4', '2', '--certs', certs, '--split-out', proved,
                    '--lean', 'Generated.M4N2Bounce', '--lean-root', root], check=True,
                   stdout=subprocess.DEVNULL)
    mods = [l.split('\t')[3].strip() for l in open(proved) if l.strip() and not l.startswith('#')]
    with open(os.path.join(root, 'BounceBatch.lean'), 'w') as f:
        for m in mods:
            f.write('import %s\n' % m)
        f.write('\n/-!\nRoot of the Lake target `BounceBatch`: the holes of\n'
                '`decidability/data/4x2-bounce-certs.txt`, each decided by a closed set and a rank\n'
                '(`Utmost/Rank.lean`), checked in pieces. The side automata read the tape in\n'
                'alternating stretches (`decidability/docket4x2/bdom.py`,\n'
                '`decidability/targets/4x2-bounce.md`), and the ranks were found as sweep ranks\n'
                '(`--sweep`), which the frontier level makes ordinary ranks; `Rank.check` takes them\n'
                'as it takes any other. The modules under `Generated/M4N2Bounce/` are not in the\n'
                'repository; write them with `python3 decidability/docket4x2/bdom.py --emit\n'
                'decidability/data/4x2-bounce-certs.txt decidability/data/4x2-bounce-proved.tsv lean`.\n'
                '-/\n')
    print('%d modules; root %s' % (len(mods), os.path.join(root, 'BounceBatch.lean')))


def main():
    a = sys.argv[1:]
    if a[0] == 'sides':
        K, E, flag, u = variant(a[1])
        sys.stdout.write(sides_line(K, E, flag, u))
    elif a[0] == '--emit':
        emit(a[1], a[2], a[3])
    elif a[0] == 'search':
        lst, outdir, tag, procs, limit = a[1], a[2], a[3], int(a[4]), int(a[5])
        variants = a[6:] or ['1.3.f']
        specs = [l.split()[0] for l in open(lst) if l.strip() and not l.startswith('#')]
        os.makedirs(outdir, exist_ok=True)
        log = os.path.join(outdir, 'log-%s.tsv' % tag)
        with ThreadPoolExecutor(procs) as ex, open(log, 'a') as f:
            futs = [ex.submit(one, s, outdir, tag, limit, variants) for s in specs]
            for fu in as_completed(futs):
                f.write(fu.result() + '\n')
                f.flush()
            f.write('DONE\n')
    else:
        sys.exit(__doc__)


if __name__ == '__main__':
    main()
