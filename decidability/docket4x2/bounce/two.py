import sys
from sim import *
from domlib import dominfo
T = parse('0LB---_0LC0RD_1LD1LB_1RB1LA')
def run(cfg, n, show=True):
    q, tape, pos = parse_cfg(cfg); lastd = None; seq = []
    for t in range(n):
        s = tape.get(pos, 0); a = T[(q, s)]
        if a is None: seq.append('HALT'); break
        if lastd == 1 and (q, s) == (1, 0):
            d, w = dominfo(tape)
            nz = [k for k in tape if tape[k]]
            seq.append((t, min(nz), max(nz), d))
            if len(d) == 1: break
        lastd = a[1]; q, pos = step(T, q, tape, pos)
    return seq
if __name__ == '__main__':
    for x in run(sys.argv[1], int(sys.argv[2])): print(x)
