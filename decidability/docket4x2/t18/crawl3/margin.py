# Margin closure for T18 on the right margin: words beyond the given cells, entered from the left in states A, C, D
import sys
spec = sys.argv[1] if len(sys.argv) > 1 else '1LA0LB_0LC---_0RD0RA_1RC0RC'
T = {}
for q, row in enumerate(spec.split('_')):
    for s in range(2):
        cc = row[3*s:3*s+3]
        T[q, s] = None if cc[0] == '-' else (int(cc[0]), 1 if cc[1] == 'R' else -1, ord(cc[2]) - 65)
D = int(sys.argv[2]) if len(sys.argv) > 2 else 12
K = int(sys.argv[3]) if len(sys.argv) > 3 else 100000
entering = sorted({tr[2] for (q, s), tr in T.items() if tr and tr[1] == 1})
def visit(w, q):
    tape = list(w) + [0] * (D + 4)
    p = 0; seen = set(); maxp = 0
    for t in range(K):
        if p < 0: return ('back', tuple(tape))
        if p >= len(tape) - 2: return ('far', None)
        key = (q, p, tuple(tape))
        tr = T[q, tape[p]]
        if tr is None: return ('halt', None)
        tape[p] = tr[0]; p += tr[1]; q = tr[2]
        # escape detection: C reading 0 with nothing beyond, or D reading x with nothing beyond (moves right forever)
        if p >= 0 and not any(tape[p+1:]) and ((q == 2 and tape[p] == 0) or (q == 3 and tape[p] == 0)):
            return ('esc', None)
    return ('lim', None)
def norm(w):
    w = list(w)
    while w and w[-1] == 0: w.pop()
    return tuple(w)
Q = {()}; fr = [()]; d = 0
while fr:
    nf = []
    for w in fr:
        for q in entering:
            o = visit(w, q)
            if o[0] == 'back':
                w2 = norm(o[1])
                if len(w2) > D: print('too long', w2); continue
                if w2 not in Q: Q.add(w2); nf.append(w2)
            elif o[0] in ('far', 'lim'): print('unresolved', w, q, o[0])
    fr = nf; d += 1
    print(d, len(Q), max(len(x) for x in Q), flush=True)
    if d > 40: break
print(sorted(Q, key=lambda x: (len(x), x))[:60])
