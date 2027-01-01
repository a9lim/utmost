import Decidability.M4N2.Crawlers.T18
import Decidability.M4N2.Crawlers.T1.Decided
import Decidability.M4N2.Crawlers.T5.Decided
import Decidability.M4N2.Crawlers.T27.Decided
import Decidability.M4N2.Crawlers.T8.Decided
import Decidability.M4N2.Crawlers.T17.Decided

/-!
# Crawlers of (4, 2)

- T18, `1LA0LB_0LC---_0RD0RA_1RC0RC`. From a canonical configuration a right pass reads
  runs of 1s three cells at a time and a left pass writes tokens back onto them. The tape grows
  only at a last run of 2 or 1. The left pass keeps the parity of the last run, and a potential
  on it bounds every halting run to three cells more than its start.
- T1, `---0LB_1LC1RD_1LA1LD_1RB0RB`. At the right end a pair of passes advances the suffix
  through either of two prefixes. Every word starting with 0 halts or reduces to a shorter word.
- T5, `---0LB_1RC1RD_0RC1RB_1LA0LD`. Four scans terminate by a weighted automaton.
  A height on its 49 states bounds returns at the left end.
- T27, `1LB---_1RC1LD_0RD0RC_1LA0LB`. A left scan preserves two return languages.
  At the right end a repeated visit removes two copies of 11000.
- T8, `---1LB_1RC1LD_1RD0RB_0LA0LB`. An eight-state weighted automaton bounds three leftward scans.
  Each return consumes another right cell or starts a drift.
- T17, `1LA0LB_0LC---_0RA1RD_1LD0RC`. A four-state weighted automaton counts runs of zero frames
  by parity. It bounds nested scans and decreases at the right frontier.

See `decidability/targets/4x2-t18.md` and `decidability/targets/4x2-crawlers2.md`.
The theorems are listed in `decidability/data/4x2-crawlers-proved.tsv`.
-/

#print axioms Decidability.M4N2.Crawlers.T18.decided
#print axioms Decidability.M4N2.Crawlers.T1.decider
#print axioms Decidability.M4N2.Crawlers.T1.decided
#print axioms Decidability.M4N2.Crawlers.T5.decider
#print axioms Decidability.M4N2.Crawlers.T5.decided
#print axioms Decidability.M4N2.Crawlers.T27.decider
#print axioms Decidability.M4N2.Crawlers.T27.decided
#print axioms Decidability.M4N2.Crawlers.T8.decider
#print axioms Decidability.M4N2.Crawlers.T8.decided
#print axioms Decidability.M4N2.Crawlers.T17.decider
#print axioms Decidability.M4N2.Crawlers.T17.decided
