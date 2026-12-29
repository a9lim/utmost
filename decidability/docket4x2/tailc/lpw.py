"""Is there a local weight (a cell's weight depends on it and the j cells below it) that falls on
every later sub-visit, on visits over the given words?"""
import sys, itertools, collections, re, pickle
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
import extcert as E
from walkabs import table, mirror, left_forever
from growth import ext

def feats(t, j):
    """counts of (pattern of the j cells below, cell) over the nonblank part"""
    t = list(t); e = ext(t); f = collections.Counter()
    for i in range(e):
        below = tuple(t[i + 1:i + 1 + j]) + (0,) * max(0, j - len(t[i + 1:i + 1 + j]))
        blank_rest = ext(t[i + 1:]) == 0
        key = ('B' if blank_rest else below, t[i])
        f[key] += 1
    return f

def later_pairs(T, u, q0, steps=200000):
    tape = list(u) + [0] * 8; pos = 0; q = q0
    fw = {0: tuple(tape)}; nsub = {0: 0}; P = []
    for i in range(steps):
        if pos + 2 >= len(tape): tape += [0] * 32
        if all(x == 0 for x in tape[pos:]) and left_forever(T, q): return 'E', P
        a = T[(q, tape[pos])]
        if a is None: return 'H', P
        tape[pos] = a[0]; q = a[2]
        if a[1] == 'L':
            w = tuple(tape[pos + 1:])
            if nsub[pos] > 0: P.append((fw[pos], w))
            nsub[pos] += 1; pos += 1; fw[pos] = w; nsub[pos] = 0
        else:
            del fw[pos]; del nsub[pos]; pos -= 1
            if pos < 0: return 'C', P
    return '?', []

def run(spec, side, words, j, cap=4000):
    T, m = table(mirror(spec) if side == 'R' else spec)
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    pairs = set()
    for w in words:
        for q in lent:
            r, P = later_pairs(T, w, q)
            for a, b in P: pairs.add((E.norm(a), E.norm(b)))
    pairs = list(pairs)
    keys = sorted({k for a, b in pairs for k in list(feats(a, j)) + list(feats(b, j))}, key=str)
    idx = {k: i for i, k in enumerate(keys)}
    A = []; bvec = []
    for a, b in pairs:
        fa, fb = feats(a, j), feats(b, j)
        row = np.zeros(len(keys))
        for k, c in fb.items(): row[idx[k]] += c
        for k, c in fa.items(): row[idx[k]] -= c
        A.append(row); bvec.append(-1)   # W(b) - W(a) <= -1
    if not pairs: return 'no later sub-visits', None
    res = linprog(np.ones(len(keys)), A_ub=np.array(A), b_ub=np.array(bvec), bounds=[(0, 50)] * len(keys), method='highs')
    if res.status != 0: return 'infeasible (%d pairs, %d features)' % (len(pairs), len(keys)), None
    return 'feasible (%d pairs)' % len(pairs), {k: round(v, 3) for k, v in zip(keys, res.x) if v > 1e-9}

if __name__ == '__main__':
    spec, side, src, j = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
    if src.endswith('.pkl'):
        words = [t for t in pickle.load(open(src, 'rb')) if len(t) <= int(sys.argv[5])]
    else:
        rx = re.compile(src); words = []
        for k in range(int(sys.argv[5]) + 1):
            for w in itertools.product((0, 1), repeat=k):
                if k and w[-1] == 0: continue
                if rx.fullmatch(''.join(map(str, reversed(w)))): words.append(w)
    print(len(words), 'words')
    r, W = run(spec, side, words, j)
    print(r); print(W)
