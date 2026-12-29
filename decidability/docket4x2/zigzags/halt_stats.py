import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from sim import parse
# direct simulation tracking leftmost visited and halting runs' structure
def runstats(spec, cells, q0, h0, fuel):
    T = parse(spec)
    tape = {i: c for i, c in enumerate(cells)}
    pos = h0; q = q0
    lo = pos
    lo_times = [0]
    for t in range(fuel):
        s = tape.get(pos, 0)
        a = T[q, s]
        if a is None:
            return ('halt', t, lo_times)
        w, d, nq = a
        tape[pos] = w; pos += d; q = nq
        if pos < lo:
            lo = pos; lo_times.append(t)
    return ('run', fuel, lo_times)

spec = sys.argv[1]
random.seed(7)
worst = {}
for trial in range(200000):
    n = random.randint(1, 40)
    cells = [random.randint(0, 1) for _ in range(n)]
    h0 = random.randint(0, n - 1)
    q0 = random.randint(0, 3)
    r = runstats(spec, cells, q0, h0, 20000)
    if r[0] == 'halt':
        # max gap between new-leftmost events, and time after last
        lt = r[2]
        gaps = [b - a for a, b in zip(lt, lt[1:])] + [r[1] - lt[-1]]
        g = max(gaps)
        key = n
        if g > worst.get(key, (0,))[0]:
            worst[key] = (g, r[1], cells, q0, h0)
for n in sorted(worst):
    g, T, cells, q0, h0 = worst[n]
    print(n, 'maxgap', g, 'haltT', T, 'ABCD'[q0], h0, ''.join(map(str, cells)))
