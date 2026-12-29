"""diag.py MODULE WL WR [TOP]: slack diagnosis of a machine module's counter level (cached sweep):
which live transitions stop a level over the parse features from being strict on every needed one."""
import importlib, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cpipe
import lplevels as LPL
M = importlib.import_module(sys.argv[1])
wl, wr = map(int, sys.argv[2:4])
name = sys.argv[1]
cache = '/private/tmp/claude-501/s/108434598446/scratchpad/c3/%s.part.%d.%d' % (name, wl, wr)
c = LPL.Cert(open(cache).read().strip())
trans, live = cpipe.live_of(c)
need = {t for t in trans if not cpipe.sweep_ok(c, t)}
c.wl, c.wr = cpipe.words(c.kl, c.dl), cpipe.words(c.kr, c.dr)
piL = [cpipe.follow(M.DL, w) for w in c.wl]; piR = [cpipe.follow(M.DR, w) for w in c.wr]
FL = cpipe.mapped(c.kl, c.dl, piL, M.lrules, set()); FR = cpipe.mapped(c.kr, c.dr, piR, M.rrules, set())
targets = {t for t in live if t in need}
print(len(live), 'live,', len(targets), 'targets')
cpipe.slack_diag(c, live, targets, FL, FR, top=int(sys.argv[4]) if len(sys.argv) > 4 else 40)
