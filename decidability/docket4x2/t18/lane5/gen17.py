import itertools
from adv import cells, cpass
T = {(0,0):(1,-1,0),(0,1):(0,-1,1),(1,0):(0,-1,2),(1,1):None,
     (2,0):(0,1,0),(2,1):(1,1,3),(3,0):(1,-1,3),(3,1):(0,1,2)}
def grows(Y):
    r = cpass(list(Y), Y[0])
    return r[0]=='stop' and r[4] is None
def gen(maxc):
    def mids(budget):
        yield ()
        for v in range(0, budget+1, 2):
            if v + 1 <= budget:
                for rest in mids(budget - v - 1):
                    yield (v,) + rest
    yield (2,)
    for y1 in range(1, maxc+1, 2):
        for m in mids(maxc - y1 - 2):
            Y = (y1,) + m + (1,)
            if sum(Y)+len(Y)-1 <= maxc: yield Y
