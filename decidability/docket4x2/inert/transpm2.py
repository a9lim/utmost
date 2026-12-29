import sys, itertools
import m2
def words(n): return [''.join(p) for p in itertools.product('01', repeat=n)]
LP = int(sys.argv[1]); LX = int(sys.argv[2])
def main():
    Xs = [x for l in range(1, LX+1) for x in words(l) if x[-1] == '1']
    R = [(x, m2.F(x)) for x in Xs]
    R = [(x, r) for x, r in R if r[0] != 'E']
    for lp in range(1, LP+1):
        for P in words(lp):
            nf = 0; types = set()
            for x, (q, u) in R:
                s = m2.F(P + x)
                if s[0] == 'E' or not s[1].endswith(u): nf += 1
                else: types.add((q, s[0]))
            if nf * 20 < len(R): print(P, nf, len(R), sorted(types))
m2.run(main)
