# cell-level: at each A-visit after D, print tape with visited region marked
import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from sim import parse
T = parse('1LB---_1LC0RC_0RD0LA_0RC1RB')
def run(cells, s, ncyc=40):
    tape = {i: c for i, c in enumerate(cells)}
    pos = s; q = 0; seenD = False; m = M = pos
    n = len(cells)
    for t in range(100000):
        sym = tape.get(pos, 0); a = T[q, sym]
        if a is None: print('halt'); return
        w, d, nq = a; tape[pos] = w; pos += d; q = nq
        m = min(m, pos); M = max(M, pos)
        if q == 3: seenD = True
        if q == 0 and seenD:
            seenD = False
            lo = min(0, m); hi = max(n - 1, M)
            s_ = ''
            for i in range(lo, hi + 1):
                c = str(tape.get(i, 0))
                if i == pos: c = '[' + c + ']'
                if i == m: c = '|' + c
                if i == M: c = c + '|'
                s_ += c
            print(s_)
            ncyc -= 1
            if ncyc == 0: return
random.seed(int(sys.argv[1]))
n = int(sys.argv[2])
cells = [random.randint(0, 1) for _ in range(n)]
s = random.randint(2, n - 3); cells[s] = 0; cells[s+1] = 0
run(cells, s, int(sys.argv[3]))
