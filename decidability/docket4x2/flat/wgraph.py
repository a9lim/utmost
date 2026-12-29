# W-dynamics with an all-blank left: from C[1] W (blank left), run to the next true right turn; record whether the
# cells left of the new turn are all blank, the new W, and extensions on the way.
import sys, itertools; sys.path.insert(0, '/private/tmp/claude-501/s/108434598446/scratchpad/flat')
from sim import parse
M = '---0LB_1LB0LC_1LA0RD_1RD1RC'; tm = parse(M)
def step_w(W, cap=100000):
    tape = [0] * 40 + [1] + [int(c) for c in W] + [0] * 40
    head = 40; q = 2; prev = 1; ext = 0
    for t in range(cap):
        if head < 2: return ('Lglide?', None, ext)
        if head > len(tape) - 4: tape = tape + [0] * 40
        x = tape[head]
        if t > 0 and q == 2 and x == 1 and prev == 1:
            lb = not any(tape[:head])
            e = max(i for i, v in enumerate(tape) if v)
            return ('turn' if lb else 'turnL', ''.join(map(str, tape[head + 1:e + 1])), ext, head - 40, ''.join(map(str, tape[30:head])))
        rb = x == 0 and not any(tape[head + 1:])
        if rb and q == 3: return ('G', None, ext)
        if q == 1 and x == 0 and not any(tape[:head]): return ('LG', None, ext)
        if rb and q == 2:
            if tape[head-1] and tape[head-2] and tape[head-3]: return ('Y', None, ext)
            ext += 1
        tr = tm[q, x]
        if tr is None: return ('H', None, ext)
        prev = q; w, d, q = tr; tape[head] = w; head += d
    return ('cap', None, ext)
if __name__ == '__main__':
    for W in sys.argv[1:]:
        seen = []
        while W is not None and len(seen) < 60:
            r = step_w(W); seen.append((W, r[:3] + (r[3:] if len(r) > 3 else ())))
            print('  ', W, '->', r)
            if r[0] != 'turn': break
            W = r[1]
        print()
