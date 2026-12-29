#!/usr/bin/env python3
"""exsearch.py SPEC [maxw] [pairs]: which frontier patterns, exempted, let a rank through.
Tries each pattern Q:[s]w.* / Q:.*w[s] (|w| <= maxw) alone, with --sweep, 20 s each; with
'pairs', also every pair of a left one and a right one."""
import subprocess, sys, itertools, re
from concurrent.futures import ThreadPoolExecutor
U = '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a2a4a1d3b37ede77e/target/release/utmost'
spec = sys.argv[1]
maxw = int(sys.argv[2]) if len(sys.argv) > 2 else 1
pairs = len(sys.argv) > 3 and sys.argv[3] == 'pairs'
lefts, rights = [], []
for q in 'ABCD':
    for s in '01':
        for L in range(maxw + 1):
            for w in itertools.product('01', repeat=L):
                w = ''.join(w)
                lefts.append('%s:[%s]%s.*' % (q, s, w))
                rights.append('%s:.*%s[%s]' % (q, w, s))
# also whole-state frontier patterns
lefts += ['ABCD:[0].*', 'ABCD:[0]1.*']
rights += ['ABCD:.*[0]', 'ABCD:.*1[0]']


def tryit(pats):
    args = ['nice', '-n', '12', U, 'rank', spec, '--sweep', '--time-limit', '20', '--threads', '1']
    for p in pats:
        args += ['--exempt', p]
    try:
        r = subprocess.run(args, capture_output=True, text=True, timeout=120)
        t = r.stdout + r.stderr
    except subprocess.TimeoutExpired:
        return pats, 'timeout'
    if 'rank found and checked' in t:
        return pats, 'RANK'
    m = re.search(r'(\d+) class transitions are left', t)
    return pats, (m.group(1) if m else '?')


cands = [[p] for p in lefts + rights]
if pairs:
    cands = [[a, b] for a in lefts for b in rights]
with ThreadPoolExecutor(int(sys.argv[4]) if len(sys.argv) > 4 else 6) as ex:
    for pats, res in ex.map(tryit, cands):
        if res == 'RANK':
            print(' + '.join(pats), res, flush=True)
print('done', file=sys.stderr)
