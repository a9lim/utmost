"""Fresh configurations in the gap model: print the gap word above the floor at every floor
start (B-start at a wall), and the macro events, until halt / walk-off / crossing / limit."""
import sys, random
import gaps

def floor_of(S, s):
    # the wall (k-1,k) with k = s (wall start) -> floor top k
    return s

def fresh(a, m_extra=None):
    """a = [a0, a1, ..., am]: gaps 3a0+1, 3a1+1, ..., 3a(m-1)+1, 3am+2 above wall top 1 (wall 0,1)."""
    S = [0, 1]; p = 1
    for i, ai in enumerate(a):
        g = 3 * ai + (2 if i == len(a) - 1 else 1)
        p += g; S.append(p)
    return S

def run(S, s, limit=200000, show=True, showall=False):
    S = set(S); n = 0
    while n < limit:
        top = max(S)
        r = gaps.parse(S, s)
        if r[0] == 'halt':
            if show: print('  HALT at', r[1]); return 'halt', n
        _, S2, ins, nxt, cross, ph, kept, cleared = r
        wall = (s - 1) in S
        if show and (wall or showall):
            Ss = sorted(S); i = Ss.index(s)
            print('  %5d %s start@%d  gaps above: %s' % (n, 'W' if wall else ' ', s, gaps.gapword(Ss[i:])))
        if cross:
            if show: print('  CROSS phase', ph, 'kept', kept[-3:], 'gaps', gaps.gapword(sorted(S2)[-8:]))
            return 'cross', n
        S = S2; n += 1
        if nxt is None:
            if show: print('  WALK'); return 'walk', n
        s = nxt
    return 'limit', n

if __name__ == '__main__':
    a = [int(x) for x in sys.argv[1].split(',')]
    S = fresh(a)
    print('fresh', gaps.gapword(S))
    run(S, 1, showall=len(sys.argv) > 2)
