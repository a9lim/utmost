# check the run-length rule for the C pass from canonical points, against the macro simulation
import random, sys
def cpass(c, u):
    """macro C pass from u; returns ('turn', A position) or ('esc',)"""
    p = u
    while True:
        if c[p] == 0:
            if not any(c[p+2:]): return ('esc',)
            c[p+1] ^= 1; p += 2
        elif c[p+1] == 1:
            c[p] = c[p+1] = 0; p -= 1
        else:
            c[p+1] = 1; return ('turn', p - 1)
def predict(c, u):
    """run-length rule; returns ('turn', A position) or ('esc',)"""
    rr = max(i for i, x in enumerate(c) if x) if any(c[u:]) else u
    if rr <= u: return ('esc',)
    # runs after separator u
    runs = []; i = u + 1
    while i <= rr:
        j = i
        while j <= rr and c[j] == 1: j += 1
        runs.append((i, j - i)); i = j + 1
    k = 0
    while k < len(runs):
        st, a = runs[k]
        last = k == len(runs) - 1
        if a % 3 == 1:
            k += 1; continue
        if a % 3 == 2:
            return ('turn', st + a - 2)
        # a % 3 == 0
        if last:
            return ('esc',) if a > 0 else ('esc',)
        st2, b = runs[k+1]
        if b == 0:
            k += 2; continue
        if b >= 2: return ('turn', st + a - 1)
        return ('turn', st + a)
    return ('esc',)
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
bad = 0; tot = 0
for it in range(200000):
    n = random.randint(1, 24)
    c = [0, 0, 0] + [0, 1, 0] + [random.randint(0, 1) for _ in range(n)] + [0] * 40
    u = 5
    a = cpass(list(c), u); b = predict(c, u)
    tot += 1
    if a != b:
        bad += 1
        if bad < 8: print(''.join(map(str, c[3:6+n])), a, b)
print('rounds', tot, 'mismatches', bad)
