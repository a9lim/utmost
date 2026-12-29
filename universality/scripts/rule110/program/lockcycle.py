"""The cycle of a locked escort: sample the gun-frame window every 77 steps
(one gun period) after a settling time, and find the smallest p such that
the window repeats after p gun periods shifted by p*(-20) cells.  Also
prints the escort's mean distance.

python3 -I lockcycle.py settle j:gap [j:gap ...]
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gunarr

settle = int(sys.argv[1])
payload = [tuple(int(b) for b in a.split(':')) for a in sys.argv[2:]]
NP = 400                      # gun periods sampled
T = settle + 77 * NP
row, lead = gunarr.build(payload, T)
W = len(row)
x = int(row, 2)
span = sum(it[1] for it in payload) + 60 * len(payload) + 900
wins = []
for t in range(T + 1):
    if t >= settle and (t - settle) % 77 == 0:
        Wt = max(W, x.bit_length())
        off = Wt - W
        k = (t - settle) // 77
        g = -20 * t / 77
        lo = int(round(-20 * settle / 77)) - 20 * k - 40   # exact gun frame
        s = format(x, '0%db' % Wt)
        a0 = lo + lead + off
        wins.append(s[a0:a0 + span])
    x = gunarr.step(x)
for p in range(1, NP // 2):
    if all(wins[i] == wins[i + p] for i in range(NP - p)):
        print('period', p, 'gun periods =', 77 * p, 'steps')
        break
else:
    print('no period up to', NP // 2)
