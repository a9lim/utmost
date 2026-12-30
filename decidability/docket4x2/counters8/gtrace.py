"""Gap-model trace: gap word at every macro step (or only wall moments / crossings with -w)."""
import sys
import gaps, gcross
def trace(S, s, wall_only=False, limit=2000):
    S = set(S); n = 0
    while n < limit:
        top = max(S)
        r = gaps.parse(S, s)
        if r[0] == 'halt': print(n, 'HALT', gcross.gapstr(S, s)); return
        _, S2, ins, nxt, cross, ph, kept, cleared = r
        tag = ''
        if cross:
            inA = ph == 0 or gcross.crossing_in_A(S2 - {ins}, top)
            tag = 'CROSS%d %s' % (ph, 'inA' if inA else 'OUT')
        if not wall_only or (s - 1) in S or cross:
            print('%4d %s %s %s' % (n, 'W' if (s - 1) in S else ' ', gcross.gapstr(S, s), tag))
        if cross and inA: return
        S = S2; n += 1
        if nxt is None: print('walk'); return
        s = nxt
if __name__ == '__main__':
    S = [int(x) for x in sys.argv[1].split(',')]; s = int(sys.argv[2])
    trace(S, s, len(sys.argv) > 3)
