"""What a glider does to the wall's time series. W hit by A, D1, D2 (and
other right-movers), at every placement; records x_{b-1} as blocks S = 10,
L = 110 (W is (L S S)^omega), the longest 1-run at the wall (6-suffix
111111 is the halt lane's depth-5 event), and whether the 3-suffix 001
(the start of an L block) comes twice within 3 steps (L L)."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'wall'))
from lib import compose, SPEC
from r110 import step

def blocks(xs):
    # xs: x_{b-1} sequence; split at each 1 that follows a 0 or starts an L
    s = ''.join(map(str, xs))
    out = []; i = s.find('11')
    if i < 0: return '?'
    i += 1           # start of a block: the second 1 of '11' begins an L? use 3-suffix instead
    return s

def run(items, T=900):
    row = compose(items, lead=60)
    n = len(row); x = int(row, 2); m = (1 << (n + 4)) - 1
    xb1, run6, suf3 = [], [], []
    for t in range(T):
        x = step(x, m)
        xb1.append((x >> 1) & 1)
        suf3.append(x & 7)
        r = 0
        while (x >> r) & 1: r += 1
        run6.append(r)
    return xb1, suf3, run6

def lblocks(suf3):
    """Sequence of choices at each 111: 's' (next 101) or 'l' (next 001)."""
    out = ''
    for i in range(len(suf3) - 1):
        if suf3[i] == 7:
            out += 's' if suf3[i + 1] == 5 else ('l' if suf3[i + 1] == 1 else '?')
    return out

if __name__ == '__main__':
    names = sys.argv[1].split(',') if len(sys.argv) > 1 else ['A', 'D1', 'D2']
    for q in (3, 7, 9, 11, 13):
        xb, s3, r6 = run([('ether', 0, 400), ('wall', q, 0)], T=400)
        print('W alone q=%d: choices' % q, lblocks(s3)[-21:], 'max run', max(r6[50:]))
        break
    for name in names:
        seen = {}
        for j in range(SPEC[name][0]):
            for gap in range(0, 28):
                xb, s3, r6 = run([('ether', 0, 60), ('g', name, j, 0), ('wall', 3, 40 + gap)], T=700)
                ch = lblocks(s3)
                # deviations from (ssl): find first index where not matching any rotation
                key = (max(r6[20:]), 'll' in ch[3:], 'sss' in ch[3:], 'lsl' in ch[3:])
                seen.setdefault(key, []).append((j, gap, ch[:60]))
        for k, v in seen.items():
            print(name, 'maxrun=%d LL=%s SSS=%s LSL=%s' % k, 'x%d' % len(v), 'e.g.', v[0][2])
