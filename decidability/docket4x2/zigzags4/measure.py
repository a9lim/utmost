# T13's termination measure on the wall model (zigzags §16).
#
# A cycle-start state is (W, x): W the walls {pos: type}, seas included (every position <= L
# and >= H is a 00 wall), the head about to start a left sweep from x (B on the 0 at x).
# One cycle = left sweep (wallmodel.left_sweep) then right sweep (wallmodel.right_sweep).
#
#   python3 measure.py exh N G      every invariant state with interior walls in [L+2, L+N),
#                                   right-sea gap <= G, one cycle each
#   python3 measure.py rand SEED K SPAN    K random invariant states, interior span SPAN
#
# Checked per cycle: the invariant is kept; if the left sea receded (a visit), PHI fell;
# otherwise PHI did not rise and SIGMA (interior walls as a binary number from L) fell.
import sys, random, collections
from wallmodel import toggle, right_sweep

PAD = 60

def left_sweep(W, x):
    """wallmodel.left_sweep, also returning the event list."""
    ev = []
    while True:
        ks = sorted((k for k in W if k < x), reverse=True)
        y, yp = ks[0], ks[1]; f = y - yp; v = W[y]
        if v == 1:
            if f >= 2:
                ev.append(('LB1', y)); del W[y]; W[y-1] = 0; x = y - 1; continue
            ev.append(('LB0', y)); del W[y]; del W[y-1]; toggle(W, y-2, 0); W[y+1] = 0
            return ('turn', y + 2), ev
        if f == 1:
            ev.append(('LC0', y)); del W[y-1]; toggle(W, y-2, 1); return ('turn', y + 1), ev
        if f == 2:
            return ('halt',), ev
        if f == 3:
            ev.append(('LC1', y)); del W[y]; W[y-1] = 1; x = y - 3; continue
        ev.append(('LC1*', y)); del W[y]; W[y-3] = 0; toggle(W, y-4, 0); W[y-2] = 0
        return ('turn', y - 1), ev

def interior(W, lo, hi):
    i = lo
    while i in W and W[i] == 0: i += 1
    L = i - 1; i = hi - 1
    while i in W and W[i] == 0: i -= 1
    H = i + 1
    return L, H, [(k, W[k]) for k in sorted(W) if L < k < H]

def blocks(I):
    out, cur = [], []
    for k, v in I:
        if cur and k == cur[-1][0] + 1: cur.append((k, v))
        else:
            if cur: out.append(cur)
            cur = [(k, v)]
    if cur: out.append(cur)
    return out

def phi(L, H, I, x):
    """[first wall 00] + sum over blocks of 2n + 2[11 or left of x], + a last-block term."""
    if not I: return 0
    bl = blocks(I)
    total = 1 if I[0][1] == 0 else 0
    for b in bl:
        total += 2 * len(b) + (2 if (b[0][1] == 1 or b[0][0] < x) else 0)
    b = bl[-1]; n = len(b); t = b[0][1]; inP = b[0][0] < x
    g = b[0][0] - (bl[-2][-1][0] if len(bl) > 1 else L)
    if t == 0 and inP:   total += -4 if n >= 2 else (-2 if g >= 4 else 0)
    elif t == 1 and inP: total += -2 if n == 1 else 0
    elif t == 1 and n == 1 and g == 3: total += 2
    return total

def sigma(I, L): return sum(2 ** (k - L) for k, _ in I)

def inv(W, L, H, x):
    return L + 2 < x <= H and (x-1) not in W and (x-2) not in W and W.get(x, 0) == 0

def cycle(L, H, I, x, st, show):
    W = {i: 0 for i in range(L - PAD, L + 1)}; W.update(dict(I)); W.update({i: 0 for i in range(H, H + PAD)})
    res, ev = left_sweep(W, x)
    if res[0] == 'halt': st['halt'] += 1; return
    x1 = right_sweep(W, res[1])
    L1, H1, I1 = interior(W, L - PAD, H + PAD)
    p0, p1 = phi(L, H, I, x), phi(L1, H1, I1, x1)
    if L1 < L: ok = p1 < p0; kind = 'visit'
    else:      ok = p1 <= p0 and sigma(I1, L1) < sigma(I, L); kind = 'other'
    ok = ok and inv(W, L1, H1, x1)
    st[(kind, 'ok' if ok else 'BAD')] += 1
    if not ok and show[0] > 0:
        show[0] -= 1
        print(kind, 'phi', p0, '->', p1, 'x', x, ' '.join('%s%d' % e for e in ev), 'x1', x1)
        print('  ', L, ' '.join('%d%s' % (k, '+' if v else 'o') for k, v in I), H, '->',
              L1, ' '.join('%d%s' % (k, '+' if v else 'o') for k, v in I1), H1)

def types(L, pos):
    I, prev, pt = [], L, 0
    for p in pos:
        t = pt if (p - prev) % 2 == 1 else 1 - pt
        I.append((p, t)); prev, pt = p, t
    return I, prev, pt

def heads(L, H, I):
    d = dict(I)
    return [x for x in range(L + 3, H + 1) if (x-1) not in d and (x-2) not in d and d.get(x, 0) == 0]

if __name__ == '__main__':
    st = collections.Counter(); show = [5]
    if sys.argv[1] == 'exh':
        N, G = int(sys.argv[2]), int(sys.argv[3])
        for mask in range(1, 1 << (N - 2)):
            I, R, rt = types(0, [2 + i for i in range(N - 2) if mask >> i & 1])
            for g in range(2, G + 1):
                if (g % 2 == 1) != (rt == 0): continue
                for x in heads(0, R + g, I): cycle(0, R + g, I, x, st, show)
    else:
        rng = random.Random(int(sys.argv[2])); K, span = int(sys.argv[3]), int(sys.argv[4])
        for _ in range(K):
            I, R, rt = types(0, sorted(rng.sample(range(2, span), rng.randint(1, span // 2))))
            H = R + rng.randint(2, 8)
            if ((H - R) % 2 == 1) != (rt == 0): H += 1
            xs = heads(0, H, I)
            if xs: cycle(0, H, I, rng.choice(xs), st, show)
    print(sorted(st.items(), key=str))
