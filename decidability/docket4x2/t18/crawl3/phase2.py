# Phase II: from "0 1 [C at u0=0] Y' 1 1 |", run macro steps until a step would read a cell < 0
# (exit), a halt, an escape, or the limit. Count growths before exit.
import itertools, collections, sys
OFF = 4
def phase2(Yp, lim=20000):
    w = '0' + Yp + '11'
    c = [0] * OFF + [int(x) for x in w] + [0] * 64
    r = OFF + len(w) - 1
    mode, p = 'C', OFF; ng = 0
    for t in range(lim):
        if mode == 'C':
            if p < OFF: return ('exit', ng, ('C', p - OFF), c, r)
            if c[p] == 0:
                if p + 1 > r + 1: return ('esc', ng, None, c, r)
                c[p+1] ^= 1; p += 2
                if c[p-1] and p - 1 > r: r = p - 1; ng += 1
                if p > r + 1: return ('esc', ng, None, c, r)
            elif c[p+1] == 1:
                c[p] = c[p+1] = 0; p -= 1
            else:
                c[p+1] = 1
                if p + 1 > r: r = p + 1; ng += 1
                mode = 'A'; p -= 1
        else:
            if p < OFF: return ('exit', ng, ('A', p - OFF), c, r)
            if c[p] == 0: c[p] = 1; p -= 1; continue
            if p - 1 < OFF: return ('exit', ng, ('A', p - OFF), c, r)
            if c[p-1] == 1: return ('halt', ng, p - OFF, c, r)
            if p - 2 < OFF: return ('exit', ng, ('A', p - OFF), c, r)
            if c[p-2] == 1: c[p-1] = 1; c[p] = 0; p -= 3
            else: c[p-1] = 1; c[p] = 0; mode = 'C'
    return ('lim', ng, None, c, r)
if __name__ == '__main__':
    K = int(sys.argv[1]); P = int(sys.argv[2])
    cnt = collections.Counter()
    for k in range(K + 1):
        for toks in itertools.product(['1', '110'], repeat=k):
            Yp = ''.join(toks)
            o = phase2(Yp)
            cnt[(o[0], o[1], o[2] if o[0] == 'exit' else None)] += 1
            if k <= P:
                reg = ''.join(map(str, o[3][OFF:o[4] + 1])) if o[0] == 'exit' else ''
                print(f"{Yp:>24} {o[0]:5} ng={o[1]} {o[2]} {reg}")
    for k, v in sorted(cnt.items(), key=str): print(k, v)
