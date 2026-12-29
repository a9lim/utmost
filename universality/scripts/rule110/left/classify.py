"""The six eventual states of Rule 110's left front, exactly.

For each branch of attractors.walk(D):
  * certificate: the least o0 and a pair (K, tau) with
      S[o + K](t) = S[o](t - tau)   for o = o0 and o0 + 1,
    every depth from o0 on forced.  Since a forced depth is a function of
    the two above it, the relation then holds for every o >= o0 by
    induction, so the branch is known at every depth (the walk to D only
    double-checks it);
  * the lab row at front-frame time 0 (cell at offset o is S[o](0)), its
    ether patches and defects (Cook widths), and the defects' speeds read
    from rows at times 0 and P (period).
Usage: python classify.py [D]
"""
import sys
from attractors import walk
from r110 import defects, patches


def seqval(s, t):
    return s[t % len(s)]


def certificate(S, P, omax):
    # S[k] is depth k-1 (S[0] = depth -1)
    def dep(o):
        return S[o + 1]
    for o0 in range(1, omax):
        for K in range(1, 40):
            if o0 + K + 1 >= omax:
                break
            for tau in range(P):
                ok = True
                for o in (o0, o0 + 1):
                    a, b = dep(o + K), dep(o)
                    if any(seqval(a, t) != seqval(b, t - tau) for t in range(P)):
                        ok = False
                        break
                if ok:
                    # double check over the whole computed range
                    good = all(seqval(dep(o + K), t) == seqval(dep(o), t - tau)
                               for o in range(o0, omax - K) for t in range(P))
                    return o0, K, tau, good
    return None


def row(S, t, D):
    return ''.join(str(seqval(S[o + 1], t)) for o in range(0, D))


def main():
    D = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    br = walk(D, 64)
    for k, (S, log) in enumerate(br):
        P = max(len(s) for s in S)
        cert = certificate(S, P, min(D, 400))
        frees = [(e, o) for e, o in log if e.startswith('f')]
        print('state', k, 'period', P, 'free depths', frees, 'certificate (o0,K,tau,check)', cert)
        r0 = row(S, 0, D)
        d = defects(r0, 0, D)
        print('   defects at t=0 (depth, cells, width):',
              [(a, b - a, w) for a, b, pl, pr, w in d][:14])
        pa = patches(r0, 0, D)
        cover = sum(b - a for a, b, p in pa)
        print('   ether patches cover %d of %d cells; first patch starts at depth %s'
              % (cover, D, pa[0][0] if pa else None))
        if cert:
            o0, K, tau, good = cert
            print('   deep pattern moves %d deeper per %d steps in the front frame: lab velocity %s'
                  % (K, tau, round(K / tau - 1, 4) if tau else 'n/a'))

if __name__ == '__main__':
    main()
