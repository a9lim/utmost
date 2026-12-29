"""Exact macro structure of AT2 (1LA0LB_1LC0RD_0LA---_0RB1RD) on 101-free words:
1. Exact last-bit invariant (0-ending -> ...00, 1-ending -> ...1).
2. Complete 4-rule dv specification on 0-ending 101-free words.
3. Exact mod-6 block collapse table for X ++ 00 1^r 00 modulo {T, G}.
4. Exact bigstep_0end recursion, with strict |U| decrease everywhere except Subcase 5d
   (V 00 1 0^t, V ending in 1, t = 4 or 0 mod 6, which gives dv^2(V) 0^{4 or 7} and |U| + 1).
5. Exact frontier-level DFA for F_loop = Sigma* C (T | G0 | ... | G5)*, forward-closed under dv."""
import random
from collections import deque
from fm import dv, strip0
from strip import strip_tg, rl, TT, GG

CORE0 = [int(c) for c in '11111100000001000100111']

# 1. Compute exact 10 CORE phases and 6 G phases
CORE_PHASES = []
cur = list(CORE0)
for _ in range(10):
    CORE_PHASES.append(cur)
    cur = strip0(dv(cur, edge=True)[1])
assert cur[-len(CORE0):] == CORE0 and cur[:-len(CORE0)] == [1]*17  # leading 000 stripped by strip0

G_PHASES = [list(GG)]
cur = list(GG)
for _ in range(5):
    nxt = dv(cur, edge=True)[1]
    if nxt[-5:] == TT: nxt = nxt[:-5]
    G_PHASES.append(nxt)
    cur = nxt
assert G_PHASES[5] == [0,0,1] + [0]*8

def ulen(w):
    i = len(w)
    while i > 0 and w[i-1] == 0: i -= 1
    return i

def table_pred(r):
    """Exact {T, G}-stripped reduction of X ++ 00 1^r 00 -> dv^{k_dv}(X) ++ 0^{c_z}."""
    if r == 0: return (0, 4)
    if r in (1, 7): return (0, 0)
    m = r % 6
    if m == 1: return (1, 0)
    if m == 2: return (0, 3)
    if m == 3: return (1, 4)
    if m == 4: return (0, 7)
    if m == 5: return (1, 7)
    return (0, 10)

def dv_0end_rule(w):
    """Exact 4-rule dv on any 0-ending 101-free word w (returns ('E', state) or ('V', w'))."""
    assert w and w[-1] == 0
    i = ulen(w)
    U, t = w[:i], len(w) - i
    if len(U) == 0: return ('E', 0)   # A
    if U == [1]: return ('E', 1)      # B
    if U == [0, 1]: return ('E', 2)   # C
    if U[-2:] == [1, 1]:
        return ('V', U[:-2] + [0, 0, 0] + [1]*(t - 1) + [0, 0])
    assert len(U) >= 3 and U[-3:] == [0, 0, 1], f"Not 101-free: {w}"
    V = U[:-3]
    r = dv(V, edge=True)
    if r[0] != 'V': return (r[0], r[1])
    return ('V', r[1] + [0, 0] + [1]*(t - 1) + [0, 0])

def bigstep_0end(w):
    """One {T, G}-stripped big step on a 0-ending 101-free word w.
    Returns ('E',), ('TO_1END', w1), or ('V', w')."""
    w, _, _ = strip_tg(w)
    w = strip0(w)
    if not w: return ('E',)
    if w[-1] == 1: return ('TO_1END', w)
    i = ulen(w)
    U, t = w[:i], len(w) - i
    if len(U) <= 1: return ('E',)
    if U[-2:] == [1, 1]:
        X = U[:-2] + [0]
        k_dv, c_z = table_pred(t - 1)
    else:
        V = U[:-3]
        if t == 2:
            nxt, _, _ = strip_tg(strip0(V))
            nxt = strip0(nxt)
            if not nxt: return ('E',)
            return ('TO_1END', nxt) if nxt[-1] == 1 else ('V', nxt)
        r1 = dv(V, edge=True)
        if r1[0] != 'V': return ('E',)
        X = r1[1]
        k_dv, c_z = table_pred(t - 1)
    cur = X
    for _ in range(k_dv):
        rr = dv(cur, edge=True)
        if rr[0] != 'V': return ('E',)
        cur = rr[1]
    nxt, _, _ = strip_tg(strip0(cur + [0]*c_z))
    nxt = strip0(nxt)
    if not nxt: return ('E',)
    return ('TO_1END', nxt) if nxt[-1] == 1 else ('V', nxt)

def gen_101free(rnd, L, end_bit=None):
    w = [rnd.randint(0, 1)]
    for _ in range(L - 1):
        if len(w) >= 2 and w[-2] == 1 and w[-1] == 0: w.append(0)
        else: w.append(rnd.randint(0, 1))
    if end_bit is not None:
        w[-1] = end_bit
        if end_bit == 1 and len(w) >= 3 and w[-3] == 1 and w[-2] == 0:
            w[-2] = 1
    return w

if __name__ == '__main__':
    rnd = random.Random(2026)

    # Check 1: Last-bit invariant on 3,000 random 101-free words
    bad_lb = 0
    for _ in range(3000):
        w = gen_101free(rnd, rnd.randint(1, 22))
        r = dv(w, edge=True)
        if r[0] == 'V':
            if w[-1] == 0 and r[1][-2:] != [0, 0]: bad_lb += 1
            if w[-1] == 1 and r[1][-1] != 1: bad_lb += 1
    print(f"[1] Last-bit invariant (3,000 random 101-free words): bad = {bad_lb}")

    # Check 2: 4-rule dv_0end_rule vs fm.dv on 3,000 random 0-ending 101-free words (incl leading 0s)
    bad_4 = 0
    for _ in range(3000):
        w = gen_101free(rnd, rnd.randint(1, 22), end_bit=0)
        r1 = dv(w, edge=True)
        r2 = dv_0end_rule(w)
        if r1[0] != r2[0]: bad_4 += 1
        elif r1[0] == 'E' and r1[1] != r2[1]: bad_4 += 1
        elif r1[0] == 'V' and r1[1] != r2[1]: bad_4 += 1
    print(f"[2] 4-rule dv_0end_rule vs fm.dv (3,000 random 0-ending words): bad = {bad_4}")

    # Check 3: bigstep_0end matches exact {T, G}-stripped fm.dv orbit on 1,000 random 0-ending words
    bad_bs = 0
    for _ in range(1000):
        w = gen_101free(rnd, rnd.randint(3, 25), end_bit=0)
        # Run bigstep_0end until E or TO_1END
        cur = list(w)
        for _ in range(500):
            res = bigstep_0end(cur)
            if res[0] != 'V': bs_out = res; break
            cur = res[1]
        # Run raw {T, G}-stripped dv until E or 1-ending!
        cur2, _, _ = strip_tg(strip0(w))
        cur2 = strip0(cur2)
        for _ in range(5000):
            if not cur2: raw_out = ('E',); break
            if cur2[-1] == 1: raw_out = ('TO_1END', cur2); break
            rr = dv(cur2, edge=True)
            if rr[0] != 'V': raw_out = ('E',); break
            cur2, _, _ = strip_tg(strip0(rr[1]))
            cur2 = strip0(cur2)
        if bs_out != raw_out:
            bad_bs += 1
            if bad_bs <= 3: print("  BS DIFF:", w, bs_out, raw_out)
    print(f"[3] bigstep_0end vs stripped fm.dv (1,000 random 0-ending words): bad = {bad_bs}")

    # Check 4: Strict |U| decrease on S_3 (all gaps >= 3, 0-ending) on 2,000 random S_3 words
    bad_s3 = 0; s3_steps = 0
    for _ in range(2000):
        k = rnd.randint(1, 8)
        w = []
        for i in range(k):
            if i: w += [0]*rnd.randint(3, 8)
            w += [1]*rnd.randint(1, 8)
        w += [0]*rnd.randint(1, 8)
        cur = w
        for _ in range(500):
            u0 = ulen(cur)
            res = bigstep_0end(cur)
            s3_steps += 1
            if res[0] == 'E': break
            if res[0] != 'V': bad_s3 += 1; break  # S_3 must never enter TO_1END!
            u1 = ulen(res[1])
            if u1 >= u0: bad_s3 += 1; break
            cur = res[1]
    print(f"[4] S_3 strict |U| decrease ({s3_steps} big steps over 2,000 words): bad = {bad_s3}")

    # Check 5: Size of minimal frontier-level DFA for F_loop = Sigma* C (T | G0 | ... | G5)*
    # Build NFA -> minimal DFA
    adj = [{0: set(), 1: set(), None: set()}]
    def ns():
        adj.append({0: set(), 1: set(), None: set()}); return len(adj) - 1
    def add_w(u, bits, v):
        cur = u
        for i, b in enumerate(bits):
            nxt = v if i == len(bits) - 1 else ns()
            adj[cur][b].add(nxt); cur = nxt
    adj[0][0].add(0); adj[0][1].add(0)
    acc_s = ns()
    for ph in CORE_PHASES: add_w(0, ph, acc_s)
    for blk in [TT] + G_PHASES: add_w(acc_s, blk, acc_s)
    def eps(S):
        st = set(S); q = deque(S)
        while q:
            u = q.popleft()
            for v in adj[u][None]:
                if v not in st: st.add(v); q.append(v)
        return frozenset(st)
    start = eps({0}); imap = {start: 0}; dfa = []; acc = set(); q = deque([start])
    while q:
        S = q.popleft(); sid = imap[S]
        if acc_s in S: acc.add(sid)
        tr = [0, 0]
        for b in (0, 1):
            nxt = set()
            for u in S: nxt |= adj[u][b]
            nc = eps(nxt)
            if nc not in imap: imap[nc] = len(imap); q.append(nc)
            tr[b] = imap[nc]
        dfa.append(tr)
    cls = [1 if i in acc else 0 for i in range(len(dfa))]
    while True:
        sig = [(cls[i], cls[dfa[i][0]], cls[dfa[i][1]]) for i in range(len(dfa))]
        mp = {}; ncls = []
        for s in sig:
            if s not in mp: mp[s] = len(mp)
            ncls.append(mp[s])
        if len(mp) == max(cls) + 1: break
        cls = ncls
    print(f"[5] Minimal frontier DFA for F_loop = Sigma* C (T|G0..G5)*: {max(cls)+1} states")
