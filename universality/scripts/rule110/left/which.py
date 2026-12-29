"""Which of the six front states does a seed reach?

python which.py T DEPTH right prefix...   (right: zeros | ether:PHASE)
or     python which.py T DEPTH right @random N LEN [rngseed]

The front window (offsets 0..DEPTH-1 at time T) is compared with each
state's row at every time shift; prints the state and shift, or None if the
window has not converged yet (try a larger T or smaller DEPTH)."""
import sys, random
from attractors import walk
from front import setup, evolve

_STATES = None


def states(D):
    global _STATES
    if _STATES is None or len(_STATES[0][0]) < D + 2:
        _STATES = walk(D + 2, 64)
    return _STATES


def identify(win):
    D = len(win)
    br = states(D)
    for k, (S, log) in enumerate(br):
        P = max(len(s) for s in S)
        for t in range(P):
            if all(S[o + 1][t % len(S[o + 1])] == int(win[o]) for o in range(D)):
                return k, t
    return None


def which(prefix, T, D, right='zeros'):
    s, off, trust = setup(T, right, prefix)
    rows, W = evolve(s, T, [T])
    r = rows[T]
    f = r.index('1')
    return identify(r[f:f + D])


if __name__ == '__main__':
    T = int(sys.argv[1]); D = int(sys.argv[2]); right = sys.argv[3]
    if sys.argv[4] == '@random':
        N = int(sys.argv[5]); L = int(sys.argv[6]); rs = int(sys.argv[7]) if len(sys.argv) > 7 else 1
        rng = random.Random(rs)
        cnt = {}
        ex = {}
        for _ in range(N):
            p = '1' + ''.join(rng.choice('01') for _ in range(L - 1))
            w = which(p, T, D, right)
            key = None if w is None else w[0]
            cnt[key] = cnt.get(key, 0) + 1
            if key not in ex or len(p) < len(ex[key]):
                ex[key] = p
        for k in sorted(cnt, key=lambda v: (v is None, v)):
            print('state', k, 'count', cnt[k], 'e.g.', ex[k])
    else:
        for p in sys.argv[4:]:
            print(p, which(p, T, D, right))
