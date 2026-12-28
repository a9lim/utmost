# Zigzag 6 (---0LB_1LC1RD_1LA1LC_1RB0RB): right-visits on short words. Notes: ../targets/4x2-zigzag6.md
import itertools, collections
spec = '---0LB_1LC1RD_1LA1LC_1RB0RB'
T = {}
for q,row in enumerate(spec.split('_')):
    for s in range(2):
        c=row[3*s:3*s+3]
        T[(q,s)] = None if c[0]=='-' else (int(c[0]), -1 if c[1]=='L' else 1, ord(c[2])-65)
def rvisit(q, w, cap=20000):
    """right-visit: head on w[0] in state q, w extends right, blanks beyond; ends when head steps left of 0."""
    tape = list(w) + [0]*(cap//4+10); pos = 0
    for k in range(cap):
        if pos >= len(tape): return ('?', k)
        a = T[(q, tape[pos])]
        if a is None: return ('H', k)
        tape[pos] = a[0]; pos += a[1]; q = a[2]
        if pos < 0:
            while tape and tape[-1] == 0: tape.pop()
            return ('R', 'ABCD'[q], tuple(tape), k+1)
    return ('?', cap, pos)
if __name__ == '__main__':
    for L in range(0, 15):
        cnt = collections.Counter(); mx = 0
        for w in itertools.product((0,1), repeat=L):
            if w and w[-1] == 0: continue
            for q in (1, 3):
                r = rvisit(q, w)
                cnt[r[0]] += 1
                if r[0] != '?': mx = max(mx, r[-1] if r[0]=='R' else r[1])
        print(L, dict(cnt), 'max steps of ending visits', mx)
