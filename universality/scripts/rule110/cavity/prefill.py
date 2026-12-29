"""Two-gun cavity with n extra B's placed in it at t = 0 (each one shifts
the A/B pairing by one, as an A-hole does), to walk the meeting zone toward
gun 1.  Reports the meeting zone per gun period and the gun-frame period of
the window [gun1 - left, gun2 + right] at the end (77 = both guns alive and
the cavity static; 0 = not periodic within the window of periods checked).

python3 -I prefill.py L n gapB T [left right]
"""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cav


def window_period(run, g1, g2, K=12, left=500, right=500):
    wins = []
    for i in range(K):
        s, off = run.string()
        p1 = int(round(g1 - 20 * run.t / 77)) + off
        p2 = int(round(g2 - 20 * run.t / 77)) + off
        wins.append(s[p1 - left:p2 + right])
        run.go(77)
    for p in range(1, K // 2):
        if all(wins[i] == wins[i + p] for i in range(K - p)):
            return p
    return 0


def build(L, n, gapB, T, gun2_gap=None):
    items = [('g', 'gun', 0, 0)]
    for i in range(n):
        items.append(('g', 'B', 0, gapB if i else 60))
    items.append(('g', 'gun', 0, L if gun2_gap is None else gun2_gap))
    row, lead = cav.build(items, T)
    g1, g2 = cav.gun_cores(row, 2)
    return row, g1, g2


def main():
    L, n, gapB, T = map(int, sys.argv[1:5])
    left = int(sys.argv[5]) if len(sys.argv) > 5 else 500
    right = int(sys.argv[6]) if len(sys.argv) > 6 else 500
    row, g1, g2 = build(L, n, gapB, T + 77 * 14)
    r = cav.Run(row)
    print('sep', g2 - g1)
    step = 77 * 4
    for t in range(0, T, step):
        r.go(step)
    m = cav.meet(r, g1, g2)
    per = window_period(r, g1, g2, left=left, right=right)
    print('n', n, 'meet', m, 'period', per)


if __name__ == '__main__':
    main()
