import sys, random, re
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from collections import Counter
# fresh-zone language, as strings of cells from M; head marked [0] if inside, '<' prefix if head left of M
def suffixes(s):
    return [s[i:] for i in range(len(s) + 1)]
def in_fr(s):
    if s.startswith('<'):
        x = s[1:]
        # suffix of (011)^k 01, trailing zeros stripped
        x = x.rstrip('0')
        return any(x == t for k in range(0, 40) for t in suffixes('011' * k + '01')[:4]) or re.fullmatch(r'(1|01|)(101)*(1)?', x) is not None and check_suffix(x)
    m = re.fullmatch(r'([01]*)\[0\]01', s.rstrip('0') if not s.endswith(']01') else s)
    return m is not None and any(m.group(1) == t for t in suffixes('010' * 40))
def check_suffix(x):
    return any(('011' * 40 + '01').endswith(x) for _ in [0])
def in_fr2(s):
    if s.startswith('<'):
        x = s[1:].rstrip('0')
        return ('011' * 60 + '01').endswith(x)
    i = s.index('[')
    pre, post = s[:i], s[i+3:].rstrip('0')
    return post == '01' and ('010' * 60).endswith(pre)
def config(Lbits, M_off, fr):
    """build (L, R) with head at A-slot. Lbits: bits left of M (tape order). fr: fresh string."""
    if fr.startswith('<'):
        cells = list(map(int, fr[1:]))
        # head somewhere inside Lbits (must be a 0 cell, A slot): choose index
        return None
    i = fr.index('[')
    pre = list(map(int, fr[:i])); post = list(map(int, fr[i+3:]))
    tape = Lbits + pre
    L = list(reversed(tape)); R = post
    return L, R
def fresh_of(L, R, M):
    # absolute: tape positions: left cells reversed L, head at len(L), then R. M is absolute index
    tape = list(reversed(L)) + [0] + R
    h = len(L)
    while tape and tape[-1] == 0 and len(tape) - 1 > h: tape.pop()
    s = ''.join(map(str, tape[M:])) if M <= len(tape) else ''
    if h >= M:
        i = h - M; s = s[:i] + '[' + s[i] + ']' + s[i+1:]
    else:
        s = '<' + s
    return s, h
random.seed(1); cnt = Counter(); bad = []
for t in range(200000):
    nl = random.randint(3, 16)
    Lbits = [1, 1] + [random.randint(0, 1) for _ in range(nl)]
    M = len(Lbits)
    if random.random() < 0.5:
        k = random.randint(0, 5); fr = random.choice(suffixes('010' * k)) + '[0]01'
        i = fr.index('[')
        pre = list(map(int, fr[:i])); post = list(map(int, fr[i+3:]))
        tape = Lbits + pre; hpos = len(tape)
        L = list(reversed(tape)); R = post
    else:
        k = random.randint(0, 5); fr = random.choice(suffixes('011' * k + '01'))
        # head inside Lbits on a 0 cell
        zs = [i for i in range(2, M) if Lbits[i] == 0]
        if not zs: continue
        hpos = random.choice(zs)
        tape = Lbits + list(map(int, fr))
        L = list(reversed(tape[:hpos])); R = tape[hpos + 1:]
    m = cycle23(L, R)
    if m[0] != 'A': cnt[m[0]] += 1; continue
    # turn cell: we need it; recompute via first diff on absolute tapes
    before = list(reversed(L)) + [0] + R
    after = list(reversed(m[1])) + [0] + m[2]
    # align: absolute positions: before head at len(L); after head at len(m[1]); left ends: both tapes start at the same absolute cell iff len(L) - ... use barrier start = 0 (L includes whole left incl. barrier 11 at index 0..1)
    # careful: cycle strips? L lists include all cells to the left; their reversed start is the leftmost cell (index 0) in both if no leftward growth
    n = max(len(before), len(after))
    pb = before + [0] * (n - len(before)); pa = after + [0] * (n - len(after))
    if len(m[1]) + 1 + len(m[2]) < 0: pass
    p = next((i for i in range(n) if pb[i] != pa[i]), None)
    s, h2 = fresh_of(m[1], m[2], M)
    ok = in_fr2(s)
    cnt[('ok' if ok else 'BAD', 'turn<M-2' if p is not None and p < M - 2 else 'turn>=M-2')] += 1
    if (not ok or p >= M - 2) and len(bad) < 8: bad.append((''.join(map(str, Lbits)), fr, hpos, s, p, M, ' '.join(m[-1])))
print(cnt)
for b in bad: print(b)
