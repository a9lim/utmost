"""The counter level of `---0LB_1LC1RB_0LD1RD_1LA0RB` (H5 in `../targets/4x2-frontier.md`).

    h5counter.py OUT [WL WR]

H5 runs a binary counter: runs of 1s separated by single 0s are digits, the last run is an
accumulator, and a frontier visit pair is one increment. The side automata below parse the
tape into those digits, with weighted features for the counter's value (left: `Rv`, and `E`,
`O` for the two parities of the pending block of 1-runs; right: `p = 2^tokens` and `rr`, the
unset tokens' weight; `J` a side, the empty runs not at the near end). The script takes the
product of the parse with a window of the last WL (left) and WR (right) cells (default 2, 3),
runs `utmost rank --sweep` over it (`UTMOST_RANK_SIDES`, `UTMOST_RANK_PARTIAL`), then finds
the remaining levels by `lplevels.py`'s LP: first over the counter features alone (the level
that falls at the increment), then over `ones,states`. Every feature is canonical (no
coordinate an affine function of another on a whole side state), since `Rank.check`
compares coefficients. The rank is checked and appended to OUT in the format `--certs` reads.
"""
import os, subprocess, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lplevels as LPL
U = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'target', 'release', 'utmost')
SPEC='---0LB_1LC1RB_0LD1RD_1LA0RB'
# left states
Z0,R2=0,1
def R1(r0,j3): return 2+3*r0+j3          # 2..7
def S(r0,j3): return 8+3*r0+j3           # 8..13
EE,ZD=14,15
KL=16
def info(a):
    if 2<=a<=7: return ('R1',)+divmod(a-2,3)
    if 8<=a<=13: return ('S',)+divmod(a-8,3)
    return (a,None,None)
def nxt(j3): return 1 if j3 in (0,2) else 2
def lstep(a,x):
    k,r0,j3=info(a)
    if a==Z0: return Z0 if x==0 else R1(0,0)
    if a==R2: return R2 if x==1 else S(1,0)
    if k=='R1': return R2 if x==1 else S(r0,nxt(j3))
    if k=='S': return R1(r0,j3) if x==1 else EE
    if a==EE: return ZD if x==0 else R1(0,0)
    return ZD if x==0 else R1(0,0)
dl=[lstep(a,x) for a in range(KL) for x in (0,1)]
def res(a,I):
    """value of the block resolved with k = j, from state a (an R1 or S state); as {coord: coef}."""
    k,r0,j3=info(a)
    if r0==0: return {}
    if j3==0: return {I['Rv']:2, 0:1}
    return {I['O']:1} if j3==1 else {I['E']:1}
def lfeats(F):
    def rv(a,x,a2,I):
        k,r0,j3=info(a)
        if a in (EE,ZD) or a2 in (EE,ZD) and a in (EE,ZD): return {}
        if (k=='R1' and x==1) or (k=='S' and x==0): return res(a,I)
        if r0==0: return {}
        return {I['Rv']:1}
    def E(a,x,a2,I):
        k2,r02,j32=info(a2)
        if r02 is None or r02==0 or j32==0: return {}     # canonical: R2, EE, ZD, Z0, j=0, r0 empty
        k,r0,j3=info(a)
        # a is R1(r0,j3) reading 0 -> S(r0,j3'), or S<->R1 with the same j (unchanged)
        if k=='R1' and x==0:
            if j3==0: return {I['Rv']:2, 0:1}
            if j3==2: return {I['E']:1}
            return {I['E']:2}
        return {I['E']:1}
    def O(a,x,a2,I):
        k2,r02,j32=info(a2)
        if r02 is None or r02==0 or j32==0: return {}
        k,r0,j3=info(a)
        if k=='R1' and x==0:
            if j3==0: return {I['Rv']:2}
            if j3==2: return {I['O']:2}
            return {I['O']:1}
        return {I['O']:1}
    F.add('Rv',rv); F.add('E',E); F.add('O',O)
    F.add('J',lambda a,x,a2,I: {I['J']:1, 0:1} if a==EE else {I['J']:1})
Z,ACC,SEPA,SEPT,F1,F2,M0,SD,EA,ET,MR,ZZ=range(12)
RT={Z:(Z,ACC),ACC:(SEPA,ACC),SEPA:(EA,F1),SEPT:(ET,F1),F1:(M0,F2),F2:(SEPT,F2),M0:(ET,SD),SD:(SEPT,SD),
    EA:(ZZ,ACC),ET:(ZZ,MR),MR:(SEPT,MR),ZZ:(ZZ,ACC)}
KR=12
dr=[RT[b][x] for b in range(KR) for x in (0,1)]
CAN=(Z,ACC,SEPA,EA,ZZ)
def rfeats(F):
    def p(b,x,b2,I):
        if b2 in CAN: return {}
        if b==SEPA and x==1: return {0:1}
        if b in (F2,M0,SD) and x==0: return {I['p']:2}
        return {I['p']:1}
    def rr(b,x,b2,I):
        if b2 in CAN: return {}
        if b==SEPA and x==1: return {}
        if b in (F2,M0) and x==0: return {I['rr']:1, I['p']:1}
        return {I['rr']:1}
    F.add('p',p); F.add('rr',rr)
    F.add('J',lambda b,x,b2,I: {I['J']:1, 0:1} if b in (EA,ET) else {I['J']:1})
def setup(std):
    line='\t'.join([SPEC,str(KL),str(KR),','.join(map(str,dl)),','.join(map(str,dr)),'0x0',''])
    c=LPL.Cert(line)
    FL=LPL.std_feats(KL,2,dl,std); lfeats(FL); FR=LPL.std_feats(KR,2,dr,std); rfeats(FR)
    return c,FL,FR
def show(c,t):
    a,q,s,b=c.decode(t[1]); a2,q2,s2,b2=c.decode(t[2])
    return '%s (%d,%s,%d,%d) -> (%d,%s,%d,%d)'%('R' if t[0] else 'L',a,chr(65+q),s,b,a2,chr(65+q2),s2,b2)
def easy(c,FL,FR,live):
    while live:
        got=LPL.build_level(c,live,FL,FR,verbose=False)
        if got is None: break
        lev,st=got; lev=LPL.compress(c,lev)
        before=len(live); live=[t for t in live if LPL.fall(lev,t)!='S']; c.levels.append(lev)
        print('  level %d: d=%d max %d strict %d left %d'%(len(c.levels),lev['d'],max(lev['w']),before-len(live),len(live)),flush=True)
    return live


def product(k,d,W):
    s0=(0,(0,)*W); states=[s0]; idx={s0:0}; i=0
    while i<len(states):
        a,win=states[i]
        for x in (0,1):
            t=(d[a*2+x],(win+(x,))[1:] if W else ())
            if t not in idx: idx[t]=len(states); states.append(t)
        i+=1
    trans=[idx[(d[a*2+x],(win+(x,))[1:] if W else ())] for (a,win) in states for x in (0,1)]
    return states,trans


def mapped(side, k, d, pi, which):
    """Features over the product automaton: the parse's features read through pi, plus std_feats(which)."""
    F = LPL.Feats(k, 2, d) if not which else LPL.std_feats(k, 2, d, which)
    base = LPL.Feats(len(set(pi)), 2, None)
    (lfeats if side == 'L' else rfeats)(base)
    for nm, rule in zip(base.names[1:], base.rules):
        F.add(nm, lambda a, x, a2, I, rule=rule: rule(pi[a], x, pi[a2], I))
    return F


def main(out, wl=2, wr=3):
    L, pdl = product(KL, dl, wl); R, pdr = product(KR, dr, wr)
    piL = [s[0] for s in L]; piR = [s[0] for s in R]
    with tempfile.TemporaryDirectory() as tmp:
        sides = os.path.join(tmp, 'sides.txt'); part = os.path.join(tmp, 'partial.txt')
        open(sides, 'w').write('%d\t%d\t%s\t%s\n' % (len(L), len(R), ','.join(map(str, pdl)), ','.join(map(str, pdr))))
        env = dict(os.environ, UTMOST_RANK_SIDES=sides, UTMOST_RANK_PARTIAL=part)
        subprocess.run([U, 'rank', SPEC, '--sweep', '--threads', '1', '--time-limit', '600'], env=env,
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        c = LPL.Cert(open(part).read().strip('\n'))
    trans = c.transitions()
    live = [t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels)]
    print('%d x %d side states, %d sweep levels, %d transitions left' % (len(L), len(R), len(c.levels), len(live)), flush=True)
    for which in (set(), {'ones', 'states'}):
        if live:
            live = easy(c, mapped('L', c.kl, c.dl, piL, which), mapped('R', c.kr, c.dr, piR, which), live)
    if live or not LPL.check(c, trans):
        sys.exit('no rank: %d transitions left' % len(live))
    open(out, 'a').write(c.line() + '\n')
    print('rank of %d levels appended to %s' % (len(c.levels), out))


if __name__ == '__main__':
    main(sys.argv[1], *map(int, sys.argv[2:4]))
