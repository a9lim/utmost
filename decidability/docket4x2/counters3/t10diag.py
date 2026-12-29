"""Slack diagnosis of T10's counter level over the parse features (cached sweep)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cpipe, t10
import lplevels as LPL
wl, wr = map(int, sys.argv[1:3])
cache = '/private/tmp/claude-501/s/108434598446/scratchpad/c3/t10.part.%d.%d' % (wl, wr)
c = LPL.Cert(open(cache).read().strip())
trans, live = cpipe.live_of(c)
c.wl, c.wr = cpipe.words(c.kl, c.dl), cpipe.words(c.kr, c.dr)
piL = [cpipe.follow(t10.DL, w) for w in c.wl]; piR = [cpipe.follow(t10.DR, w) for w in c.wr]
FL = cpipe.mapped(c.kl, c.dl, piL, t10.lrules, set()); FR = cpipe.mapped(c.kr, c.dr, piR, t10.rrules, set())
# targets: C reading 0 turning to A (the digit sets), and A reading 1 turning to B
targets = set()
for t in live:
    a, q, s, b = c.decode(t[1]); a2, q2, s2, b2 = c.decode(t[2])
    if (q, s) == (2, 0) or (q, s) == (0, 1):
        targets.add(t)
print(len(live), 'live,', len(targets), 'targets')
cpipe.slack_diag(c, live, targets, FL, FR, top=int(sys.argv[3]) if len(sys.argv) > 3 else 40)
