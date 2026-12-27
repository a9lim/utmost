"""Run every candidate's milestone check up to a bound given on the command
line (default 2000), plus a few starts with long orbits."""
import sys
import d28, d37, d44, d53
from check import check

N = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
LONG = [6171, 77031, 837799, 8400511, 63728127, 2**40 + 1, 3**30 + 2]
# candidate 1 with its spare entry filled (leading zeros are erased)
S44B = "---0RA0RC2RB_2LD1RB1RC2RB_0LD2RC3RB3RC_0RA1LD2LD3LD"
for name, spec, mod, stop, he in [
    ("(4,4)", d44.SPEC, d44, {1}, (0, 0)),
    ("(4,4)b", S44B, d44, {1}, (0, 0)),
    ("(2,8)", d28.SPEC, d28, {2}, (1, 1)),
    ("(5,3)", d53.SPEC, d53, {1}, (0, 0)),
    ("(3,7)", d37.SPEC, d37, {1}, (0, 0)),
]:
    print(name, spec)
    ok = check(spec, mod.start, mod.decode, stop, range(1, N + 1), halt_entry=he)
    ok = ok and check(spec, mod.start, mod.decode, stop, LONG, halt_entry=he)
    if not ok:
        sys.exit(1)
