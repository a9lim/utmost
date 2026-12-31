import Decidability.M4N2.Crawlers.T18
import Decidability.M4N2.Crawlers.T1.Decided

/-!
# Crawlers of (4, 2)

- T18, `1LA0LB_0LC---_0RD0RA_1RC0RC`. From a canonical configuration a right pass reads
  runs of 1s three cells at a time and a left pass writes tokens back onto them. The tape grows
  only at a last run of 2 or 1. The left pass keeps the parity of the last run, and a potential
  on it bounds every halting run to three cells more than its start.
- T1, `---0LB_1LC1RD_1LA1LD_1RB0RB`. At the right end a pair of passes advances the suffix
  through either of two prefixes. Every word starting with 0 halts or reduces to a shorter word.

See `decidability/targets/4x2-t18.md` and `decidability/targets/4x2-crawlers2.md`.
The theorems are listed in `decidability/data/4x2-crawlers-proved.tsv`.
-/

#print axioms Decidability.M4N2.Crawlers.T18.decided
#print axioms Decidability.M4N2.Crawlers.T1.decider
#print axioms Decidability.M4N2.Crawlers.T1.decided
