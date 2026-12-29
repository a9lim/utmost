# cell-level simulation tracking cycles (A entries after D) with leftmost visited m and right end
import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from sim import parse
T = parse(sys.argv[1] if len(sys.argv) > 1 else '1LB---_1LC0RC_0RD0LA_0RC1RB')
def has11left(tape, pos):
    ks = [k for k, v in tape.items() if v and k < pos]
    for k in ks:
        if tape.get(k - 1, 0) == 1: return True
    return False
random.seed(2)
stats = {}
maxstall = 0; ex = None
for trial in range(3000):
    n = random.randint(4, 24)
    cells = [random.randint(0, 1) for _ in range(n)]
    tape = {i: c for i, c in enumerate(cells)}
    # start: A on a slot at position s with R[0]=0
    s = random.randint(1, n - 1); tape[s] = 0; tape[s + 1] = 0
    pos = s; q = 0; seenD = False
    m = pos; hi = max(n, s + 2)
    hist = []
    stall = 0
    for t in range(200000):
        sym = tape.get(pos, 0); a = T[q, sym]
        if a is None: break
        w, d, nq = a; tape[pos] = w; pos += d; q = nq
        if q == 3: seenD = True
        if pos < m: m = pos; mdec = True
        if pos > hi: hi = pos
        if q == 0 and seenD:
            seenD = False
            if not has11left(tape, pos): break
            key = (m, hi)
            hist.append(key)
            if len(hist) >= 2:
                if hist[-1][0] == hist[-2][0]:
                    stall += 1
                    if hist[-1][1] > hist[-2][1]:
                        stats['grow_nomdec'] = stats.get('grow_nomdec', 0) + 1
                else:
                    stall = 0
                if stall > maxstall: maxstall = stall; ex = (cells, s)
            if len(hist) > 5000: break
print(stats, 'max stall', maxstall, ex)
