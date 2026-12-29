"""Period of Rule 110's left-edge region as a function of depth (offset window).
Uses the triangular structure: offsets o depend on offsets <= o, so we can
simulate only the first D offsets of the edge frame exactly forever.
x_o(t+1) = F(x_{o-2}(t), x_{o-1}(t), x_o(t)), x_{-1} = x_{-2} = 0, x_0 = 1.
Usage: python edge110b.py D T seed
"""
import random, sys
def F(a,b,c): return (110 >> (a*4+b*2+c)) & 1
D = int(sys.argv[1]); T = int(sys.argv[2]); sd = int(sys.argv[3])
rng = random.Random(sd)
x = [1] + [rng.randint(0,1) for _ in range(D-1)]
if sd < 0: x = [1] + [0]*(D-1)   # single cell
hist = []
for t in range(T):
    ext = [0,0] + x
    x = [F(ext[o], ext[o+1], ext[o+2]) for o in range(D)]
    hist.append(tuple(x))
# for each depth d, period of the last half of the history restricted to [0,d)
def period(d):
    h = [r[:d] for r in hist[T//2:]]
    for p in range(1, len(h)//2):
        if all(h[i]==h[i+p] for i in range(len(h)-p)): return p
    return None
for d in [4,8,12,16,24,32,48,64,96,128,192,256,384,512]:
    if d <= D: print(d, period(d))
