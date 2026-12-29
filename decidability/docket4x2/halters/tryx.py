#!/usr/bin/env python3
"""tryx.py SPEC SIDE PAT... : rank search (--sweep, 40 s) with every halt-soon frontier pattern
of side SIDE (L, R, LR or -) exempted, plus the extra patterns PAT."""
import subprocess, sys
U = '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a2a4a1d3b37ede77e/target/release/utmost'
H = '/private/tmp/claude-501/s/108434598446/scratchpad/halters/haltsoon.py'
spec, side = sys.argv[1], sys.argv[2]
extra = sys.argv[3:]
hs = subprocess.run(['python3', H, spec, '4', '80'], capture_output=True, text=True).stdout.split('\n')
pats = []
for line in hs:
    if not line.strip():
        continue
    p = line.split('\t')[0]
    isleft = ':[' in p
    if ('L' in side and isleft) or ('R' in side and not isleft):
        pats.append(p)
pats += extra
args = [U, 'rank', spec, '--sweep', '--time-limit', '40', '--threads', '2']
for p in pats:
    args += ['--exempt', p]
r = subprocess.run(args, capture_output=True, text=True)
t = (r.stdout + r.stderr).strip().split('\n')
print(len(pats), 'patterns;', [l for l in t if 'rank found' in l or 'left with no' in l or 'NO RANK' in l])
