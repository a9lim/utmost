import sys, collections
from tc import tails
import extcert as E
from walkabs import left_forever

def ext(t, a=0):
    k = len(t)
    while k > a and t[k-1] == 0: k -= 1
    return max(k - a, 0)

def visit_stats(T, u, q0, steps=200000):
    """simulate the visit; for every sub-visit that is not the first of its cell, the growth G
    of the word below since the cell's frame started (the frame of cell p: word tape[p+1:])"""
    tape = list(u) + [0] * 8; pos = 0; q = q0
    # frames: for each position p currently open (head deeper than p), ext of tape[p+1:] at frame start, and #sub-visits
    start_ext = {0: ext(tape, 1)}; nsub = {0: 0}
    Gs = []
    for i in range(steps):
        if pos + 2 >= len(tape): tape += [0] * 32
        if all(x == 0 for x in tape[pos:]) and left_forever(T, q): return 'E', Gs
        a = T[(q, tape[pos])]
        if a is None: return 'H', Gs
        tape[pos] = a[0]; q = a[2]
        if a[1] == 'L':
            # sub-visit of cell pos on tape[pos+1:]
            if nsub[pos] > 0:
                Gs.append(ext(tape, pos + 1) - start_ext[pos])
            nsub[pos] += 1
            pos += 1
            start_ext[pos] = ext(tape, pos + 1); nsub[pos] = 0
        else:
            del start_ext[pos]; del nsub[pos]
            pos -= 1
            if pos < 0: return 'C', Gs
    return '?', Gs

if __name__ == '__main__':
    for line in open(sys.argv[1]):
        spec, side = line.split()
        T, lent, ts = tails(spec, side, int(sys.argv[2]) if len(sys.argv) > 2 else 1000, 40)
        c = collections.Counter(); outc = collections.Counter(); mx = 0
        for t in ts:
            for q in lent:
                r, Gs = visit_stats(T, t, q)
                outc[r] += 1
                c.update(Gs)
        print(spec, side, dict(outc), 'G:', sorted(c.items()), flush=True)
