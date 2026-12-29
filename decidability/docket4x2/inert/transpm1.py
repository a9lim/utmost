import sys, itertools
import m1
def words(n): return [''.join(p) for p in itertools.product('01', repeat=n)]
def wd(u): return bin(u)[2:][::-1] if u else ''
LP = int(sys.argv[1]); LX = int(sys.argv[2]); which = sys.argv[3]
fn = {'D': m1.D, 'A': m1.A, 'B': m1.B}[which]
def ev(w):
    try: r = fn(m1.num(w))
    except m1.Inf: return 'I'
    return 'H' if r is None else wd(r)
def main():
    Xs = [x for l in range(1, LX+1) for x in words(l) if x[-1] == '1']
    R = [(x, ev(x)) for x in Xs]
    R = [(x, r) for x, r in R if r not in ('H', 'I')]
    for lp in range(1, LP+1):
        for P in words(lp):
            nf = 0
            for x, u in R:
                s = ev(P + x)
                if s in ('H', 'I') or not s.endswith(u): nf += 1
            if nf * 20 < len(R): print(P, nf, len(R))
m1.run(main)
