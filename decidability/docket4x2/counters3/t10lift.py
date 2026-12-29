"""T10: the baseline sweep's levels (closed set's own sides) lifted to the parse product, then LP."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cpipe, t10
import lplevels as LPL
wl, wr = map(int, sys.argv[1:3])
SP = '/private/tmp/claude-501/s/108434598446/scratchpad/c3/'
fine = LPL.Cert(open(SP + 't10.part.%d.%d' % (wl, wr)).read().strip())
coarse = LPL.Cert(open(SP + 't10.base.part').read().strip())
fine.levels = cpipe.lift(fine, coarse, coarse.levels)
trans, live = cpipe.live_of(fine)
need = {t for t in trans if not cpipe.sweep_ok(fine, t)}
# lex check: no lifted level may fail before a strict one
bad = 0
for t in trans:
    for L in fine.levels:
        f = LPL.fall(L, t)
        if f == 'F': bad += 1; break
        if f == 'S': break
print('lifted %d levels; %d live, %d needed, %d of %d fail' % (len(fine.levels), len(live), sum(t in need for t in live), bad, len(trans)))
c = fine
c.wl, c.wr = cpipe.words(c.kl, c.dl), cpipe.words(c.kr, c.dr)
piL = [cpipe.follow(t10.DL, w) for w in c.wl]; piR = [cpipe.follow(t10.DR, w) for w in c.wr]
FL = cpipe.mapped(c.kl, c.dl, piL, t10.lrules, set()); FR = cpipe.mapped(c.kr, c.dr, piR, t10.rrules, set())
live = cpipe.finish(c, FL, FR, live, need)
left = [t for t in live if t in need]
print('left', len(left))
for t in left[:30]: print('  ', cpipe.show(c, t, c.wl, c.wr))
if not left:
    print('CHECK', cpipe.close(c, trans, live, need))
if left and os.environ.get('DIAG'):
    cpipe.slack_diag(c, live, set(left), FL, FR, top=60)
