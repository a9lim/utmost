#!/usr/bin/env python3
"""bclosed.py SPEC OUT K P SKIP STEPS BLOCK... : a closed set for a BT machine from its own runs:
evtc's translated-cycler patterns, plus bpat.py's generalized orbits of seeds, iterated: run
`utmost rank SPEC --closed ... --exempt both frontiers` and add the orbit of every stray it names,
and of every span-6 start that evtc's run() leaves unresolved, until utmost accepts it."""
import os, re, subprocess, sys, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import evtc
HERE = os.path.dirname(os.path.abspath(__file__))
U = os.environ.get('UTMOST', os.path.join(HERE, '..', '..', '..', 'target', 'release', 'utmost'))
spec, out, K, P, SKIP, STEPS = sys.argv[1:7]
blocks = sys.argv[7:]
def orbit(seed):
    r = subprocess.run(['python3', os.path.join(HERE, 'bpat.py'), spec, seed, SKIP, STEPS, K, P] + blocks,
                       capture_output=True, text=True)
    if r.returncode: print('seed', seed, r.stderr.strip()); return []
    return r.stdout.split()
pats = list(dict.fromkeys(evtc.collect(spec)))
tm = evtc.parse(spec)
seeds = []
L = int(os.environ.get('SPAN', '6'))
for q in range(4):
    for bits in itertools.product((0, 1), repeat=L):
        for h in range(L):
            tape = {i: b for i, b in enumerate(bits)}
            if evtc.run(tm, q, tape, h, 20000)[0] == 'unres':
                c = ''.join(map(str, bits))
                seeds.append('%s:%s[%s]%s' % ('ABCD'[q], c[:h], c[h], c[h + 1:]))
print(len(seeds), 'unresolved seeds')
have = set(pats)
for i, s in enumerate(seeds[:int(os.environ.get('MAXSEEDS', '40'))]):
    for p in orbit(s):
        if p not in have: have.add(p); pats.append(p)
print(len(pats), 'patterns')
for it in range(20):
    open(out, 'w').write('\n'.join(pats) + '\n')
    args = [U, 'rank', spec, '--sweep', '--time-limit', '1', '--threads', '1', '--exempt', 'ABCD:.*[0]', '--exempt', 'ABCD:[0].*']
    for p in pats: args += ['--closed', p]
    r = subprocess.run(args, capture_output=True, text=True)
    t = r.stdout + r.stderr
    m = re.search(r'error: \S+: (\S+) is exempted and neither', t)
    if 'fails its check' in t:
        print('not closed'); break
    if m:
        print('stray', m.group(1))
        new = [p for p in orbit(m.group(1)) if p not in have]
        if not new: print('no new patterns'); break
        for p in new: have.add(p); pats.append(p)
        continue
    print('accepted:', re.findall(r'side_states=\S+', t), len(pats), 'patterns')
    break
