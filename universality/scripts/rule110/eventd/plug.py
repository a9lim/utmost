"""Plugs: does anything small, dropped into the front's stream, absorb it
for a long time with nothing passing to its right?

Row: the front's exact eventual pattern (state 3 or 4, depth 700), ether,
junk at 200 cells past the pattern (random J cells, or a named glider set),
ether, a wall 2000 cells further.  A probe column 150 cells right of the
junk records when anything passes (the column stops being 7-periodic).
Per seed: the longest quiet stretch after the stream's arrival, and the
quiet stretch at the end of the run.  A permanent plug would show a final
quiet stretch that grows with T.

python3 -I plug.py STATE J NSEEDS T [seed0]
"""
import sys, os, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'left'))
from chain import build_chain
from r110 import GLIDERS

def step(x): return (x ^ (x << 1)) | (x & ~(x >> 1))

def make(state, junk, D=700, d=200, L=2000):
    row, pos = build_chain(state, D, [], L + 400)
    i = D + d
    from r110 import ES
    while row[i:i + 14] != ES:
        i += 1
    row = row[:i] + junk + row[i:]
    end = i + len(junk) + L
    while row[end] != '1':
        end += 1
    row = row[:end + 1]
    probe = len(row) - 1 - (i + len(junk) + 150)    # bit index from the wall
    return row, i, probe

def quiet(row, probe, T, t_from):
    x = int(row, 2)
    hist = []
    devs = []
    for t in range(T):
        hist.append((x >> probe) & 7)
        if t >= 7 and hist[t] != hist[t - 7]:
            devs.append(t)
        x = step(x)
    devs = [t for t in devs if t >= t_from]
    if not devs:
        return T - t_from, T - t_from, 0
    gaps = [b - a for a, b in zip(devs, devs[1:])]
    return (max(gaps) if gaps else 0), T - devs[-1], len(devs)

if __name__ == '__main__':
    state, J, N, T = (int(a) for a in sys.argv[1:5])
    seed0 = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    t_from = 1200
    if J == 0:
        for name in ('none', 'C2', 'C1', 'C3', 'Ebar', 'F', 'G', 'B', 'D1'):
            junk = '' if name == 'none' else GLIDERS[name]
            row, i, probe = make(state, junk)
            print(name, quiet(row, probe, T, t_from))
        sys.exit()
    best = []
    for s in range(seed0, seed0 + N):
        rnd = random.Random(s)
        junk = ''.join(rnd.choice('01') for _ in range(J))
        row, i, probe = make(state, junk)
        mg, fq, nd = quiet(row, probe, T, t_from)
        best.append((fq, mg, nd, s, junk))
    best.sort(reverse=True)
    import collections
    hist = collections.Counter(min(fq // 500, 20) * 500 for fq, mg, nd, s, j in best)
    print('final quiet (500-step bins):', dict(sorted(hist.items())))
    for b in best[:8]:
        print(b)
