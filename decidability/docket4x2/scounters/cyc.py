"""Translated cyclers among left visits (4x2-scounters.md section 6). For every no-00 word to N
cells and every visit state, run the visit; if it goes 600 cells past the word, record the
state and the window of W cells behind the head each time the head first reaches a new cell
(after 300 cells), and report the period in cells and the window, with a canonical form of the
window (its least rotation by the period). usage: cyc.py SPEC N [W]"""
import sys, itertools, collections
from lexprobe import table, enter_states
from m5bad import no00
spec, N = sys.argv[1], int(sys.argv[2]); W = int(sys.argv[3]) if len(sys.argv) > 3 else 40
T = table(spec, 'L')
fams = collections.Counter(); ex = {}
for n in range(1, N + 1):
    for w in no00(n):
        for q0 in enter_states(T):
            t = list(w) + [0] * 1200; p = 0; q = q0; deep = 0; rec = {}
            res = None
            for s in range(10 ** 6):
                a = T[(q, t[p])]
                if a is None: break
                x, d, q2 = a; t[p] = x; p += d; q = q2
                if p < 0: break
                if p > deep:
                    deep = p
                    if deep > n + 300:
                        key = (q, tuple(t[deep - W:deep + 1]))
                        if key in rec:
                            per = deep - rec[key][0]; steps = s - rec[key][1]
                            res = (per, steps, ''.join(map(str, t[deep - W:deep])), 'ABCD'[q]); break
                        rec[key] = (deep, s)
                    if deep > n + 1100: break
            if res:
                per, steps, win, st = res
                # canonical: the last per cells behind the head
                core = win[-per:] if per <= W else win
                fams[(per, steps, core, st)] += 1
                ex.setdefault((per, steps, core, st), (''.join(map(str, w)), 'ABCD'[q0]))
for k, c in sorted(fams.items(), key=lambda kv: -kv[1]):
    print('period %d cells / %d steps, front state %s, repeating block (deep end last) %s : %d starts, e.g. %s in %s' % (k[0], k[1], k[3], k[2], c, ex[k][1], ex[k][0]))
