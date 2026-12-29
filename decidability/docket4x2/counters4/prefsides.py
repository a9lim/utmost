#!/usr/bin/env python3
"""prefsides.py LSPEC LPREF RSPEC RPREF CLOSED SECONDS -- MACHINE [--lean]: side automata that
track the run in progress (`../runsides.py`'s K.P specs) times a memory of the first PREF cells
read after the blanks at the far end (the shape of the tape's far end, which a run automaton
forgets), through `utmost rank --sweep` on one thread over the closed set CLOSED."""
import os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
import runsides as RS
U = os.path.join(HERE, '..', '..', '..', 'target', 'release', 'utmost')

def product(spec, m):
    n, d = RS.auto(spec)
    # prefix memory: () blank; tuple of first symbols after the blanks, frozen at length m
    def pstep(p, x):
        if p == () and x == 0:
            return ()
        return p + (x,) if len(p) < m else p
    start = ((), 0)
    idx = {start: 0}; st = [start]; out = []
    i = 0
    while i < len(st):
        p, r = st[i]
        for x in (0, 1):
            nx = (pstep(p, x), d[r * 2 + x])
            if nx not in idx:
                idx[nx] = len(st); st.append(nx)
            out.append(idx[nx])
        i += 1
    return len(st), out

def main():
    a = sys.argv[1:]
    lean = '--lean' in a
    a = [x for x in a if x != '--lean']
    k = a.index('--')
    ls, lp, rs, rp, closed, secs = a[:6]
    spec = a[k + 1]
    kl, dl = product(ls, int(lp)); kr, dr = product(rs, int(rp))
    with tempfile.TemporaryDirectory() as tmp:
        f = os.path.join(tmp, 'sides.txt')
        line = '%d\t%d\t%s\t%s\n' % (kl, kr, ','.join(map(str, dl)), ','.join(map(str, dr)))
        open(f, 'w').write(line)
        args = [U, 'rank', spec, '--sweep', '--threads', '1', '--time-limit', secs, '--closed', '@' + closed]
        if lean:
            args += ['--lean', 'machine']
        r = subprocess.run(args, env=dict(os.environ, UTMOST_RANK_SIDES=f), capture_output=True, text=True)
    if lean:
        if r.returncode:
            sys.exit('no rank')
        sys.stdout.write(r.stdout); return
    last = [l for l in (r.stdout + r.stderr).splitlines() if 'rank found' in l or 'NO RANK' in l or 'left with' in l]
    print('%d x %d: %s' % (kl, kr, ' | '.join(last[-2:])))
    print('sides', line.strip().replace('\t', ' '))

if __name__ == '__main__':
    main()
