# From [X 0 0] T C[0] (C at the right end), with T having no 00: run until the next extension, halt, glide,
# or the head entering the X region (left of the 00); report the outcome and, at the next extension, the new
# tail T' (after the last 00) and how many zeros precede it.
import sys, itertools
sys.path.insert(0, '/private/tmp/claude-501/s/108434598446/scratchpad/flat')
from sim import parse
M = '---0LB_1LB0LC_1LA0RD_1RD1RC'; tm = parse(M)
def go(T, pad=12, cap=100000):
    tape = [0] * 40 + [0] * pad + [int(c) for c in T] + [0] * 40
    x0 = 40 + pad - 2  # the leftmost of the "00" just before T is at x0? no: zeros occupy [40, 40+pad)
    head = 40 + pad + len(T); q = 2; first = True
    for t in range(cap):
        if head > len(tape) - 4: tape = tape + [0] * 40
        x = tape[head]
        rb = x == 0 and not any(tape[head + 1:])
        if head < 40 + pad - 1: return ('X', q, tape[head])
        if rb and q == 3: return ('G',)
        if rb and q == 2 and not first:
            if tape[head-1] and tape[head-2] and tape[head-3]: return ('Y',)
            s = ''.join(map(str, tape[:head])); i = s.rfind('00')
            return ('E', s[i+2:], len(s) - len(s.lstrip('0')))
        first = False
        tr = tm[q, x]
        if tr is None: return ('H',)
        w, d, q = tr; tape[head] = w; head += d
    return ('cap',)
if __name__ == '__main__':
    from collections import Counter
    c = Counter(); ex = {}
    for L in range(1, int(sys.argv[1]) + 1):
        for bits in itertools.product('01', repeat=L):
            T = ''.join(bits)
            if '00' in T or T[-1] != '1' or T[0] != '1': continue
            r = go(T)
            k = r[0] if r[0] != 'X' else 'X%s%d' % ('ABCD'[r[1]], r[2])
            c[k] += 1
            if r[0] == 'E': print(T, '->', r[1])
    print(c)
