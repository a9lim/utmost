# Zigzag 5 (0LA0RB_1RA0LC_1LD---_1LB0LD): table and a run helper. Notes: ../targets/4x2-zigzag5.md
import itertools, collections
spec = '0LA0RB_1RA0LC_1LD---_1LB0LD'
T = {}
for q,row in enumerate(spec.split('_')):
    for s in range(2):
        c=row[3*s:3*s+3]
        T[(q,s)] = None if c[0]=='-' else (int(c[0]), -1 if c[1]=='L' else 1, ord(c[2])-65)
def run(q, cells, pos, cap=500000):
    tape = dict((i, c) for i, c in enumerate(cells) if c)
    for k in range(cap):
        s = tape.get(pos, 0); a = T[(q, s)]
        if a is None: return ('H', k)
        if a[0]: tape[pos] = 1
        else: tape.pop(pos, None)
        pos += a[1]; q = a[2]
        lo = min(tape) if tape else 10**9; hi = max(tape) if tape else -10**9
        if q == 0 and pos < lo: return ('L', k)        # A left of all ones: runs left forever
        if hi <= pos and q in (0, 1):                     # glider check: A or B at/after last one
            # A on 0 with the only 1s behind...: simulate the known glider: lone 1 with blanks right
            if q == 0 and tape.get(pos - 1, 0) == 1 and pos - 1 == hi and tape.get(pos, 0) == 0: pass
        if tape and hi < pos - 2 and q in (0,1,2,3): pass
    return ('?', cap)
