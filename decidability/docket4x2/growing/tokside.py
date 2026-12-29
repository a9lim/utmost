#!/usr/bin/env python3
"""tokens.py's token side automata with evtc's closed set and a short limit (4x2-growing.md).

    tokside.py MACHINE KL EL GL KR ER GR [--time S] [--exempt PAT] [--lean]
"""
import os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
from tokens import automaton, U

a = sys.argv[1:]
lean = '--lean' in a
if lean: a.remove('--lean')
t = '40'
if '--time' in a:
    i = a.index('--time'); t = a[i + 1]; del a[i:i + 2]
ex = []
while '--exempt' in a:
    i = a.index('--exempt'); ex += ['--exempt', a[i + 1]]; del a[i:i + 2]
m = a[0]
p = [None if x == '-' else int(x) for x in a[1:7]]
dl = automaton(p[0], p[1], p[2], None)
dr = automaton(p[3], p[4], p[5])
with tempfile.TemporaryDirectory() as tmp:
    sides = os.path.join(tmp, 's.txt')
    open(sides, 'w').write('%d\t%d\t%s\t%s\n' % (len(dl) // 2, len(dr) // 2, ','.join(map(str, dl)), ','.join(map(str, dr))))
    closed = os.path.join(tmp, 'c.txt')
    open(closed, 'w').write(subprocess.run([sys.executable, os.path.join(HERE, '..', 'evtc.py'), m],
                                           capture_output=True, text=True, check=True).stdout)
    args = [U, 'rank', m, '--sweep', '--threads', '1', '--time-limit', t, '--closed', '@' + closed] + ex
    if lean: args += ['--lean', 'machine']
    r = subprocess.run(args, env=dict(os.environ, UTMOST_RANK_SIDES=sides), capture_output=True, text=True)
if lean:
    sys.stdout.write(r.stdout); sys.exit(r.returncode)
last = [l for l in (r.stdout + r.stderr).splitlines() if 'RANK' in l or 'rank found' in l or 'left' in l]
print('%d x %d: %s' % (len(dl) // 2, len(dr) // 2, ' | '.join(last[-2:])[:160]))
