"""Look at one near-field seed: every `every` steps, the defects (gun-frame
position, width) from the gun to gun + span, A's (width 6) dropped.

python3 -I nearlook.py seed T every [span]     (seed's d, w as in near.py)
python3 -I nearlook.py bits:d:BITS T every [span]
"""
import os
import random
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'program'))
sys.path.insert(0, os.path.join(HERE, '..', 'swap'))
import gunarr                                   # noqa: E402
import st                                       # noqa: E402

CORE = 41


def setup(arg):
    if arg.startswith('bits:'):
        _, d, bits = arg.split(':')
        return int(d), bits
    sd = int(arg)
    r = random.Random(10 ** 6 + sd)
    d = r.randint(0, 40)
    w = r.randint(6, 30)
    rng = random.Random(sd)
    bits = ''.join(rng.choice('01') for _ in range(w))
    return d, bits


if __name__ == '__main__':
    d, bits = setup(sys.argv[1])
    T, every = int(sys.argv[2]), int(sys.argv[3])
    span = int(sys.argv[4]) if len(sys.argv) > 4 else 900
    row, lead = gunarr.build([], T)
    a = lead + 28 + CORE + d
    row = row[:a] + bits + row[a + len(bits):]
    W = len(row)
    x = int(row, 2)
    print('d', d, 'bits', bits)
    for t in range(T + 1):
        if t % every == 0:
            Wt = max(W, x.bit_length())
            off = Wt - W
            s = format(x, '0%db' % Wt)
            g = lead + 28 + off + round(-20 * t / 77)
            ds, _ = st.defects(s, max(0, g - 300), min(Wt, g + span))
            items = ['%d:w%d' % (aa - g, ww) for aa, bb, pl, pr, ww in ds if ww != 6]
            print(t, ' '.join(items), flush=True)
        x = gunarr.step(x)
