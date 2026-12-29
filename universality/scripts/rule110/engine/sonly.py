"""Rows that hold an s-only wall (x_{b-1} = (10)^omega): the cone.py
backbone is the background (1110)^inf.  How long does s^omega last from
(1110)^n 111 and its rotations, and what does the left front do?"""
import sys
def step(x): return (x ^ (x << 1)) | (x & ~(x >> 1))
def life(row, T=20000):
    x = int(row, 2)
    xb = []
    for t in range(T):
        xb.append((x >> 1) & 1)
        x = step(x)
    s = ''.join(map(str, xb))
    # last time the alternation 1010 broke
    last = 0
    for t in range(1, T):
        if xb[t] == xb[t - 1]: last = t
    return last, s
if __name__ == '__main__':
    for n in (5, 10, 20, 40, 80, 160):
        for rot in range(4):
            bg = ('1110' * (n + 2))[rot:rot + 4 * n]
            for tail in ('111', '1', '11', '0111', '10111'):
                row = (bg + tail).lstrip('0')
                last, s = life(row, T=4 * 4 * n + 400)
                if last < 3:
                    pass
                print(n, rot, tail, 'alternation breaks last at', last, s[:40])
            break
