import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from frclose import suffixes, in_fr2, fresh_of
from collections import Counter
random.seed(int(sys.argv[1])); cnt = Counter(); bad = []
for t in range(int(sys.argv[2])):
    nl = random.randint(1, int(sys.argv[3]))
    Lbits = [1, 1] + [random.randint(0, 1) for _ in range(nl)]
    M = len(Lbits)
    if random.random() < 0.5:
        k = random.randint(0, 6); fr = random.choice(suffixes('010' * k)) + '[0]01'
        i = fr.index('[')
        tape = Lbits + list(map(int, fr[:i])); hpos = len(tape)
        L = list(reversed(tape)); R = list(map(int, fr[i+3:]))
    else:
        k = random.randint(0, 6); fr = '<' + random.choice(suffixes('011' * k + '01'))
        zs = [i for i in range(2, M) if Lbits[i] == 0]
        if not zs: continue
        hpos = random.choice(zs)
        tape = Lbits + list(map(int, fr[1:]))
        L = list(reversed(tape[:hpos])); R = tape[hpos + 1:]
    m = cycle23(L, R)
    if m[0] != 'A': cnt[m[0]] += 1; continue
    before = list(reversed(L)) + [0] + R
    after = list(reversed(m[1])) + [0] + m[2]
    if len(m[1]) < 2 or after[:2] != [1, 1] or len(L) - len(m[1]) > len(L):
        cnt['barrier'] += 1; continue
    n = max(len(before), len(after))
    pb = before + [0] * (n - len(before)); pa = after + [0] * (n - len(after))
    p = next((i for i in range(n) if pb[i] != pa[i]), None)
    if p is None or (pb[p], pa[p]) != (0, 1) or p < 2:
        cnt['not a rise'] += 1; continue
    s, h2 = fresh_of(m[1], m[2], M)
    ok = in_fr2(s)
    key = ('Fr ok' if ok else 'Fr BAD', 'turn<M' if p < M else 'turn>=M')
    cnt[key] += 1
    if key != ('Fr ok', 'turn<M') and len(bad) < 10:
        bad.append((''.join(map(str, Lbits)), fr, hpos, s, p, M, ' '.join(m[-1])))
print(cnt)
for b in bad: print(b)
