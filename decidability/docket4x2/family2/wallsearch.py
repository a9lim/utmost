#!/usr/bin/env python3
"""wallsearch.py MACHINE CLOSED TIME PROCS MAXW: try exempting X:.*[h]w (right half exactly w) for
X in each single state and ABCD, h in . 0 1, w every word up to MAXW cells ending in 1; print ranks."""
import sys, subprocess, itertools
from concurrent.futures import ThreadPoolExecutor
U = '/Users/a9lim/Work/utmost/.claude/worktrees/agent-adee6d9ee4b9130b5/target/release/utmost'
m, closed, T, P, MW = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
pats = []
for L in range(1, MW + 1):
    for w in itertools.product('01', repeat=L):
        w = ''.join(w)
        if w[-1] != '1':
            continue
        for X in ['ABCD', 'A', 'B', 'C', 'D']:
            for h in '.01':
                pats.append('%s:.*[%s]%s' % (X, h, w))
def one(p):
    r = subprocess.run(['nice', '-n', '12', U, 'rank', m, '--sweep', '--threads', '1', '--closed', '@' + closed,
                        '--exempt', p, '--time-limit', T], capture_output=True, text=True)
    out = r.stdout + r.stderr
    ok = 'rank found and checked' in out
    lv = [l for l in out.split('\n') if 'rank found' in l or 'NO RANK' in l]
    return p, ok, (lv[0][:90] if lv else '')
with ThreadPoolExecutor(P) as ex:
    for p, ok, l in ex.map(one, pats):
        if ok:
            print('OK', p, l, flush=True)
print('DONE')
