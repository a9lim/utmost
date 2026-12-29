"""Follow one breed.py seed: every DT steps, the converter's x and every
non-A object within SPAN cells right of it (x relative to the converter),
with each object's absolute x so deposits (stationary in the lab) show.

python3 -I breedtrace.py STATE MODE SEED T DT [SPAN]
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'conv'))
import convlib as C          # noqa: E402
import zoo                   # noqa: E402
from breed import near_debris  # noqa: E402

state = int(sys.argv[1]); mode = sys.argv[2]; seed = int(sys.argv[3])
T, DT = int(sys.argv[4]), int(sys.argv[5])
span = int(sys.argv[6]) if len(sys.argv) > 6 else 6000
jk = zoo.junk(mode, seed)
row, i = C.make(state, jk, L=T // 2 + span + 6000)
times = list(range(DT, T + 1, DT))
snaps, n = C.evolve(row, times)
for t in times:
    x0, deb = near_debris(snaps[t], n, t, i - t // 2 - 400, span)
    print(t, None if x0 is None else x0 - i, [(nm, d, None if x0 is None else x0 - i + d) for nm, d in deb][:12], flush=True)
