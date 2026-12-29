"""T10: how many right-frontier overflows happen outside the closed set before a run enters it
or halts, from structured starts (header 11, units 0d0 with random fragile/solid B-zones and
check cells, optional sentinel)."""
import random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit
from collections import Counter
T = audit.parse('0LA1LB_0RC1RB_1LA0RD_0RB---')
pats = audit.load(os.path.join(os.path.dirname(__file__), '../triage/sets/0LA1LB_0RC1RB_1LA0RD_0RB---.evctr2'))
def start(rng, nunits, pf, ps, pe):
    t = [1, 1]
    for _ in range(nunits):
        r = rng.random()
        a = 1 if r < pf else (2 if r < pf + ps else 0)
        t += [1] * a + [0, rng.randint(0, 1), 1 if rng.random() < pe else 0]
    if rng.random() < 0.5:
        t += [1, 0, 1]
    return t
def run(t, steps):
    pad = 40
    tape = [0] * pad + t + [0] * (steps // 4 + 50)
    pos, q = pad, 1
    hi = pad + len(t) - 1
    ovf_out = 0
    for i in range(steps):
        if i % 4 == 0 and audit.member(pats, q, tape, pos):
            return 'enter', i, ovf_out
        s = tape[pos]
        a = T[q, s]
        if a is None:
            return 'halt', i, ovf_out
        w, d, q2 = a
        if pos > hi:
            hi = pos
            if q == 2 and not audit.member(pats, q, tape, pos):
                ovf_out += 1
                if SHOW: print('   ovf at', i, audit.show(q, tape, pos))
        tape[pos] = w
        pos += d
        q = q2
        if pos < 1:
            tape = [0] * pad + tape; pos += pad; hi += pad
    return 'open', steps, ovf_out
SHOW = os.environ.get('SHOW')
if __name__ != '__main__':
    raise SystemExit
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
res = Counter(); worst = Counter()
for k in range(int(sys.argv[2]) if len(sys.argv) > 2 else 2000):
    n = rng.randint(1, 10)
    t = start(rng, n, rng.choice([0.05, 0.15, 0.3]), rng.choice([0, 0.05, 0.15]), rng.choice([0, 0.02, 0.1]))
    r, i, o = run(t, 400000)
    res[(r, o)] += 1
    if SHOW and o: print(r, i, o, ''.join(map(str, t)))
    if r != 'halt' and o >= worst[r]:
        worst[r] = o
        if o >= 3: print(r, i, o, ''.join(map(str, t)))
print(sorted(res.items()))
