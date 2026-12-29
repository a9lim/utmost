"""Construct, minimize, and exhaustively verify a forward-closed Mitm (L-DFA x state x sym x R-DFA)
covering D: .* CORE (T | G0 | ... | G5)* [0] with arbitrary left context (including 101s).
Satisfies dL[0][0] == 0 and dR[0][0] == 0 (exact far-end blank invariance, matching sim.py)."""
from collections import deque

T_TM = {
    (0, 0): (1, -1, 0), (0, 1): (0, -1, 1),
    (1, 0): (1, -1, 2), (1, 1): (0,  1, 3),
    (2, 0): (0, -1, 0), (2, 1): None,
    (3, 0): (0,  1, 1), (3, 1): (1,  1, 3),
}

CORE0 = '11111100000001000100111'
TT = '00100'
TT_W = '01011'
G0 = '00111111100'
G5 = '00100000000'
G5_W = '01011111111'

def rev(s): return s[::-1]

def trace_dv_from(word, n_visits=1):
    tape = {i: int(c) for i, c in enumerate(word)}
    pos = len(word); q = 3; first = True; visits = 0
    hi = max([k for k, v in tape.items() if v] + [-1])
    min_p = pos
    out = []
    while True:
        s = tape.get(pos, 0)
        if not first and q == 3 and s == 0 and pos > hi:
            visits += 1
            if visits == n_visits:
                l_str = ''.join(str(tape.get(i, 0)) for i in range(0, pos))
                out.append((l_str, q, s, ''))
                break
        first = False
        min_p = min(min_p, pos)
        l_str = ''.join(str(tape.get(i, 0)) for i in range(0, pos))
        r_hi = max([k for k, v in tape.items() if v and k > pos] + [pos])
        r_str = ''.join(str(tape.get(i, 0)) for i in range(pos + 1, r_hi + 1))
        out.append((l_str, q, s, r_str))
        wv, d, nq = T_TM[(q, s)]
        tape[pos] = wv
        if wv and pos > hi: hi = pos
        pos += d; q = nq
    assert min_p >= 0
    return out

core_trace = trace_dv_from(CORE0, 10)
core_phases = []
for l_str, q, s, r_str in core_trace:
    if q == 3 and s == 0 and r_str == '' and l_str not in core_phases:
        core_phases.append(l_str)
core_phases = core_phases[:-1]  # 10 phases

G_phases = [G0]
cur_g = G0
g_traces = []
for i in range(5):
    tr = trace_dv_from(cur_g, 1)
    g_traces.append(tr)
    nxt = tr[-1][0]
    nxt_base = nxt[:-len(TT)] if nxt.endswith(TT) else nxt
    G_phases.append(nxt_base)
    cur_g = nxt_base
assert G_phases[5] == G5

class NFA:
    def __init__(self):
        self.adj = [{0: set(), 1: set(), None: set()}]
    def new_state(self):
        self.adj.append({0: set(), 1: set(), None: set()})
        return len(self.adj) - 1
    def add_edge(self, u, sym, v):
        self.adj[u][sym].add(v)
    def add_word(self, u, word, v=None):
        cur = u
        for i, ch in enumerate(word):
            b = int(ch)
            nxt = v if (v is not None and i == len(word) - 1) else self.new_state()
            self.add_edge(cur, b, nxt)
            cur = nxt
        if not word and v is not None:
            self.add_edge(u, None, v)
        return cur

def determinize_simple(build_fn):
    nfa = NFA()
    color = {}
    build_fn(nfa, color)
    def eps_closure(S):
        st = set(S); q = deque(S)
        while q:
            u = q.popleft()
            for v in nfa.adj[u][None]:
                if v not in st: st.add(v); q.append(v)
        return frozenset(st)
    start = eps_closure({0})
    id_map = {start: 0}
    dfa = []
    dcol = []
    q = deque([start])
    while q:
        S = q.popleft()
        dcol.append(frozenset(color[u] for u in S if u in color))
        trans = [0, 0]
        for b in (0, 1):
            nxt = set()
            for u in S: nxt |= nfa.adj[u][b]
            nxt_c = eps_closure(nxt)
            if nxt_c not in id_map:
                id_map[nxt_c] = len(id_map)
                q.append(nxt_c)
            trans[b] = id_map[nxt_c]
        dfa.append(trans)
    n = len(dfa)
    cmap = {}; cls = []
    for c in dcol:
        if c not in cmap: cmap[c] = len(cmap)
        cls.append(cmap[c])
    while True:
        sig = [(cls[i], cls[dfa[i][0]], cls[dfa[i][1]]) for i in range(n)]
        mp = {}; ncls = []
        for s in sig:
            if s not in mp: mp[s] = len(mp)
            ncls.append(mp[s])
        if len(mp) == max(cls) + 1: break
        cls = ncls
    c0 = cls[0]
    if c0 != 0: cls = [0 if c == c0 else (c0 if c == 0 else c) for c in cls]
    m = max(cls) + 1
    mdfa = [None] * m
    for i in range(n):
        c = cls[i]
        if mdfa[c] is None: mdfa[c] = [cls[dfa[i][0]], cls[dfa[i][1]]]
    return mdfa

def add_trie(nfa, root, words, color, tag):
    trie = {(): root}
    for w in words:
        cur = root
        pref = ()
        for ch in w:
            b = int(ch)
            np = pref + (b,)
            if np not in trie:
                ns = nfa.new_state()
                nfa.add_edge(cur, b, ns)
                trie[np] = ns
            cur = trie[np]
            pref = np
        color[cur] = (tag, w)

core_lefts = sorted(set(x[0] for x in core_trace))
core_lefts_nz = sorted(set(x.lstrip('0') for x in core_lefts if x.lstrip('0')))
g_lefts = sorted(set(x[0] for tr in g_traces for x in tr))
tg_lefts = sorted(set(
    s[:k] for s in [TT, TT_W, '0000100', '0100100', '1100100',
                    G5, G5_W, '0000111111100', '0100111111100', '1100111111100']
    for k in range(len(s) + 1)
))

def build_L(nfa, color):
    # State 0 = 0* (far-left blanks only!). MUST keep 0 -> 0 cleanly!
    nfa.add_edge(0, 0, 0)
    # Any non-empty prefix 0* 1 {0,1}* goes to s_any:
    s_any = nfa.new_state()
    nfa.add_edge(0, 1, s_any)
    nfa.add_edge(s_any, 0, s_any)
    nfa.add_edge(s_any, 1, s_any)
    p_block = nfa.new_state()
    color[p_block] = ('BLOCK',)
    # From state 0 (all blanks left), CORE phases all start with '1'
    for ph in core_phases:
        assert ph[0] == '1'
        nfa.add_word(0, ph, p_block)
        nfa.add_word(s_any, ph, p_block)
    for blk in [TT] + G_phases:
        nfa.add_word(p_block, blk, p_block)
    # Active CORE lefts: from state 0 only non-0-leading strings (lstrip '0'), from s_any all core_lefts!
    add_trie(nfa, 0, core_lefts_nz, color, 'C0')
    add_trie(nfa, s_any, core_lefts, color, 'C')
    add_trie(nfa, p_block, g_lefts, color, 'G')
    add_trie(nfa, p_block, tg_lefts, color, 'TG')

core_rights = sorted(set(x[3] for x in core_trace))
g_rights = sorted(set(x[3] for tr in g_traces for x in tr))
core_mid = sorted(set(rs[:-2] for rs in core_rights if rs.endswith('01')))
core_mid_b = sorted(set(rs[:-2] for rs in core_rights if rs.endswith('11')))
g_mid = sorted(set(rs[:-2] for rs in g_rights if rs.endswith('01')))
tg_sufs = sorted(set(
    s[k:] for s in [TT_W, G5_W, '11011', '11011111111']
    for k in range(1, len(s))
))

def build_R(nfa, color):
    nfa.add_edge(0, 0, 0)
    color[0] = ('BLANK',)
    u1 = nfa.add_word(0, '1')
    color[u1] = ('R1',)
    p_tail = nfa.new_state()
    color[p_tail] = ('TAIL',)
    nfa.add_word(0, rev('01'), p_tail)
    nfa.add_word(p_tail, rev(TT_W), p_tail)
    nfa.add_word(p_tail, rev(G5_W), p_tail)
    p_tail_b = nfa.new_state()
    color[p_tail_b] = ('TAIL_B',)
    nfa.add_word(0, rev('11'), p_tail_b)
    nfa.add_word(p_tail, rev('11011'), p_tail_b)
    nfa.add_word(p_tail, rev('11011111111'), p_tail_b)
    add_trie(nfa, p_tail, [rev(s) for s in set(core_mid) | set(g_mid) | set(tg_sufs)], color, 'RT')
    add_trie(nfa, p_tail_b, [rev(s) for s in core_mid_b], color, 'RB')

dL = determinize_simple(build_L)
dR = determinize_simple(build_R)
assert dL[0][0] == 0 and dR[0][0] == 0
print(f"Initial L-DFA: {len(dL)} states, R-DFA: {len(dR)} states (total classes: {len(dL)*8*len(dR)})")

nL, nR = len(dL), len(dR)
revL = [[[] for _ in range(2)] for _ in range(nL)]
for a in range(nL):
    for bit in (0, 1): revL[dL[a][bit]][bit].append(a)
revR = [[[] for _ in range(2)] for _ in range(nR)]
for b in range(nR):
    for bit in (0, 1): revR[dR[b][bit]][bit].append(b)

N = nL * 8 * nR
def idx(a, q, s, b): return ((a * 4 + q) * 2 + s) * nR + b

alive = bytearray([1] * N)
rev_tm = {q2: [] for q2 in range(4)}
for (q, s), act in T_TM.items():
    if act is not None:
        wv, d, nq = act
        rev_tm[nq].append((q, s, wv, d))

queue = deque()
for a in range(nL):
    for b in range(nR):
        k = idx(a, 2, 1, b)
        alive[k] = 0
        queue.append((a, 2, 1, b))

dead_cnt = len(queue)
while queue:
    a2, q2, s2, b2 = queue.popleft()
    for q, s, wv, d in rev_tm[q2]:
        if d == 1:
            b = dR[b2][s2]
            for a in revL[a2][wv]:
                k = idx(a, q, s, b)
                if alive[k]:
                    alive[k] = 0; dead_cnt += 1
                    queue.append((a, q, s, b))
        else:
            a = dL[a2][s2]
            for b in revR[b2][wv]:
                k = idx(a, q, s, b)
                if alive[k]:
                    alive[k] = 0; dead_cnt += 1
                    queue.append((a, q, s, b))

print(f"GFP done! Alive: {N - dead_cnt} / {N}")

def run_dfa(dfa, word):
    st = 0
    for ch in word: st = dfa[st][int(ch)]
    return st

# Forward-reachable subset from ALL {(a, 3, 0, 0)} for a in .* CORE_i (T|G0..G5)*
seed_a = set()
for a0 in range(nL):
    for ph in core_phases:
        na = a0
        for ch in ph: na = dL[na][int(ch)]
        seed_a.add(na)
q_a = deque(seed_a)
while q_a:
    a = q_a.popleft()
    for blk in [TT] + G_phases:
        na = a
        for ch in blk: na = dL[na][int(ch)]
        if na not in seed_a: seed_a.add(na); q_a.append(na)

reach = bytearray(N)
rq = deque()
for a in seed_a:
    k = idx(a, 3, 0, 0)
    assert alive[k], f"Seed state {a} not alive!"
    reach[k] = 1
    rq.append((a, 3, 0, 0))

while rq:
    a, q, s, b = rq.popleft()
    wv, d, nq = T_TM[(q, s)]
    if d == 1:
        na = dL[a][wv]
        for s2 in (0, 1):
            for pb in revR[b][s2]:
                k = idx(na, nq, s2, pb)
                assert alive[k], "Reachable state died?!"
                if not reach[k]:
                    reach[k] = 1; rq.append((na, nq, s2, pb))
    else:
        nb = dR[b][wv]
        for s2 in (0, 1):
            for pa in revL[a][s2]:
                k = idx(pa, nq, s2, nb)
                assert alive[k], "Reachable state died?!"
                if not reach[k]:
                    reach[k] = 1; rq.append((pa, nq, s2, nb))

def minimize_mitm(dL, dR, reach):
    nL, nR = len(dL), len(dR)
    while True:
        old_nL, old_nR = nL, nR
        clsL = []; mp = {}
        for a in range(nL):
            row = bytes(reach[a * 8 * nR : (a + 1) * 8 * nR])
            if row not in mp: mp[row] = len(mp)
            clsL.append(mp[row])
        while True:
            sig = [(clsL[a], clsL[dL[a][0]], clsL[dL[a][1]]) for a in range(nL)]
            mp = {}; ncls = []
            for s in sig:
                if s not in mp: mp[s] = len(mp)
                ncls.append(mp[s])
            if len(mp) == max(clsL) + 1: break
            clsL = ncls
        c0 = clsL[0]
        if c0 != 0: clsL = [0 if c == c0 else (c0 if c == 0 else c) for c in clsL]
        mL = max(clsL) + 1
        ndL = [None] * mL
        nreach = bytearray(mL * 8 * nR)
        for a in range(nL):
            c = clsL[a]
            if ndL[c] is None:
                ndL[c] = [clsL[dL[a][0]], clsL[dL[a][1]]]
                nreach[c * 8 * nR : (c + 1) * 8 * nR] = reach[a * 8 * nR : (a + 1) * 8 * nR]
        dL, nL, reach = ndL, mL, nreach

        clsR = []; mp = {}
        for b in range(nR):
            col = bytes(reach[k * nR + b] for k in range(nL * 8))
            if col not in mp: mp[col] = len(mp)
            clsR.append(mp[col])
        while True:
            sig = [(clsR[b], clsR[dR[b][0]], clsR[dR[b][1]]) for b in range(nR)]
            mp = {}; ncls = []
            for s in sig:
                if s not in mp: mp[s] = len(mp)
                ncls.append(mp[s])
            if len(mp) == max(clsR) + 1: break
            clsR = ncls
        c0 = clsR[0]
        if c0 != 0: clsR = [0 if c == c0 else (c0 if c == 0 else c) for c in clsR]
        mR = max(clsR) + 1
        ndR = [None] * mR
        nreach = bytearray(nL * 8 * mR)
        for b in range(nR):
            c = clsR[b]
            if ndR[c] is None:
                ndR[c] = [clsR[dR[b][0]], clsR[dR[b][1]]]
                for k in range(nL * 8):
                    nreach[k * mR + c] = reach[k * nR + b]
        dR, nR, reach = ndR, mR, nreach
        if nL == old_nL and nR == old_nR:
            break
    return dL, dR, reach

mdL, mdR, mreach = minimize_mitm(dL, dR, reach)
print(f"MINIMIZED Mitm: L-DFA={len(mdL)} states, R-DFA={len(mdR)} states, marked={sum(mreach)} / {len(mdL)*8*len(mdR)}")

# INDEPENDENT EXHAUSTIVE VERIFICATION
def verify_mitm(dL, dR, marked):
    nL, nR = len(dL), len(dR)
    def ix(a, q, s, b): return ((a * 4 + q) * 2 + s) * nR + b
    assert dL[0][0] == 0, "dL[0][0] != 0!"
    assert dR[0][0] == 0, "dR[0][0] != 0!"
    for a in range(nL):
        for b in range(nR):
            assert not marked[ix(a, 2, 1, b)], "Halting state marked!"
    revL = [[[] for _ in range(2)] for _ in range(nL)]
    for a in range(nL):
        for bit in (0, 1): revL[dL[a][bit]][bit].append(a)
    revR = [[[] for _ in range(2)] for _ in range(nR)]
    for b in range(nR):
        for bit in (0, 1): revR[dR[b][bit]][bit].append(b)
    for a in range(nL):
        for q in range(4):
            for s in range(2):
                for b in range(nR):
                    if not marked[ix(a, q, s, b)]: continue
                    wv, d, nq = T_TM[(q, s)]
                    if d == 1:
                        na = dL[a][wv]
                        for s2 in (0, 1):
                            for pb in revR[b][s2]:
                                assert marked[ix(na, nq, s2, pb)], f"Not R-closed at {(a,q,s,b)}"
                    else:
                        nb = dR[b][wv]
                        for s2 in (0, 1):
                            for pa in revL[a][s2]:
                                assert marked[ix(pa, nq, s2, nb)], f"Not L-closed at {(a,q,s,b)}"
    for u in ['', '0', '00', '101', '10101', '110100101', '01011']:
        for ph in core_phases:
            for tail in ['', TT, G0, TT+G0, G0+TT, G5+TT+G_phases[3]]:
                a = run_dfa(dL, u + ph + tail)
                assert marked[ix(a, 3, 0, 0)], f"Missing {u} + phase + {tail}!"
    print("INDEPENDENT EXHAUSTIVE VERIFICATION PASSED 100%!")

verify_mitm(mdL, mdR, mreach)
