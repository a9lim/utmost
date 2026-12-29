"""Extent's V' with call edges that need only not increase the measure (a nested repeat, caught at
run time, ends a chain of calls whose measure stays put): a probe, not a Lean family."""
import sys, inspect, textwrap
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
import extcert as E, esccert as ES
src = textwrap.dedent(inspect.getsource(E.Machine.potential))
assert src.count('(g1 - 1) * B + 1') == 1 and src.count('(ext(f2[0]) - self.lo(f)) * B + 1') == 1
src = src.replace('(g1 - 1) * B + 1', '(g1 - 1) * B').replace('(ext(f2[0]) - self.lo(f)) * B + 1', '(ext(f2[0]) - self.lo(f)) * B')
ns = dict(E.__dict__)
exec(src, ns)
class RM(E.Machine):
    potential = ns['potential']
srcE = textwrap.dedent(inspect.getsource(ES.EM.potential))
n1 = srcE.count('(g1 - 1) * B + 1'); n2 = srcE.count('(ext(f2[0]) - self.lo(f)) * B + 1')
srcE = srcE.replace('(g1 - 1) * B + 1', '(g1 - 1) * B').replace('(ext(f2[0]) - self.lo(f)) * B + 1', '(ext(f2[0]) - self.lo(f)) * B')
nsE = dict(ES.__dict__); exec(srcE, nsE)
class REM(ES.EM):
    potential = nsE['potential']
