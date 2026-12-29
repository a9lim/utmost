"""The period-9 background that holds a P3 wall, and its interface with
ether. (1) temporal period and drift of (001111011)^inf on a ring;
(2) ether (left) | bg9 (right) | wall, for every pair of phases: does the
wall stay in P3, and where is the interface after T steps.
Usage: python3 bg9.py [T]
"""
import sys
def rule(a, b, c): return (110 >> (a * 4 + b * 2 + c)) & 1
def ring(x): n = len(x); return [rule(x[i - 1], x[i], x[(i + 1) % n]) for i in range(n)]
W = [int(c) for c in "001111011"]
rows = [W]
for _ in range(30): rows.append(ring(rows[-1]))
for t in range(1, 30):
    for s in range(9):
        if rows[t] == W[s:] + W[:s]: print(f"(1) bg9: row t={t} is row 0 shifted by {s}"); break
    else: continue
    break
print("(1) rows:", [''.join(map(str, r)) for r in rows[:4]])
def step(x): return (x & ~(x >> 1)) | (x ^ (x << 1))
def suf(x, k): return x & ((1 << k) - 1)
E = "00010011011111"
T = int(sys.argv[1]) if len(sys.argv) > 1 else 600
res = {}
for ce in range(14):
    for cb in range(9):
        bg = ''.join(W[(i + cb) % 9] and '1' or '0' for i in range(9 * 30))
        # need the wall cut to keep P3: try each bg cut, accept those that start P3-cycling
        eth = ''.join(E[(i + ce) % 14] for i in range(14 * 40))
        s = eth + bg
        s = s.rstrip('0')
        x = int(s, 2)
        seq = []
        y = x
        for t in range(T + 9):
            if t >= T: seq.append(suf(y, 5))
            y = step(y)
        cyc = [0b01111, 0b11001, 0b11011]
        p3 = any(all(seq[i] == cyc[(i + o) % 3] for i in range(9)) for o in range(3))
        res[(ce, cb)] = p3
ok = [k for k, v in res.items() if v]
print(f"(2) ether|bg9|wall still P3 after {T} steps: {len(ok)} of {len(res)} phase pairs; e.g. {ok[:8]}")
