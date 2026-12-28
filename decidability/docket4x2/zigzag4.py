import sys, itertools
T = {}
spec = '---1LB_1LC0LB_1RD0LA_0RD1RC'
for q,row in enumerate(spec.split('_')):
    for s in range(2):
        c=row[3*s:3*s+3]
        T[(q,s)] = None if c[0]=='-' else (int(c[0]), -1 if c[1]=='L' else 1, ord(c[2])-65)

def run(q, tape, pos, cap, log=None):
    """tape: dict. returns ('H',steps) or ('E',steps) when D on blank with all blank to the right, or ('?',cap)"""
    for k in range(cap):
        if q == 3 and all(v == 0 for p, v in tape.items() if p >= pos):
            return 'E', k, tape, pos
        s = tape.get(pos, 0)
        a = T[(q, s)]
        if log is not None: log.append((k, q, pos, dict(tape)))
        if a is None:
            return 'H', k, tape, pos
        tape[pos] = a[0]; pos += a[1]; q = a[2]
    return '?', cap, tape, pos

def show(tape, pos, q):
    lo = min([p for p,v in tape.items() if v] + [pos]) ; hi = max([p for p,v in tape.items() if v] + [pos])
    return ''.join(('[%d]'%tape.get(p,0) if p==pos else str(tape.get(p,0))) for p in range(lo, hi+1)) + ' ' + 'ABCD'[q]

if __name__ == '__main__':
    # starts with blank left half-tape: head at 0, cells >= 0 arbitrary up to span N
    worst = {}
    for N in range(1, 15):
        mx = (0, None); unk = 0
        for q in range(4):
            for cells in itertools.product((0,1), repeat=N):
                tape = {i: c for i, c in enumerate(cells) if c}
                r, k, _, _ = run(q, tape, 0, 200000)
                if r == '?': unk += 1
                if k > mx[0] and r != '?': mx = (k, (q, cells, r))
        print(N, 'unresolved', unk, 'longest', mx)
