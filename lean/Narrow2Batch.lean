import Decidability.M4N2.Narrow.N22.Decided
import Decidability.M4N2.Narrow.N23.Decided
import Decidability.M4N2.Narrow.N26.Decided
import Decidability.M4N2.Narrow.N27.Decided
import Decidability.M4N2.Narrow.N30.Decided
import Decidability.M4N2.Narrow.N31.Decided
import Decidability.M4N2.Narrow.N34Decided
import Decidability.M4N2.Narrow.N36.Decided
import Decidability.M4N2.Narrow.N37
import Decidability.M4N2.Narrow.N38.Example
import Decidability.M4N2.Narrow.N42.Blocks
import Decidability.M4N2.Narrow.N43.Exact
import Decidability.M4N2.Narrow.N43.Witness
import Decidability.M4N2.Narrow.N48.Decided
import Decidability.M4N2.Narrow.N49.Decided
import Decidability.M4N2.Narrow.N50.Decided
import Decidability.M4N2.Narrow.N53.Decided
import Decidability.M4N2.Narrow.N54.Decided
import Decidability.M4N2.Narrow.N55.Decided
import Decidability.M4N2.Narrow.N56.Decided
import Decidability.M4N2.Narrow.N57.Decided
import Decidability.M4N2.Narrow.N65.Decided

/-!
Root of the Lake target `Narrow2Batch`: holes of `(4, 2)` from the narrow survey
(`decidability/targets/4x2-narrow.md`, `4x2-growing.md`), whose frontier visits grow with the
word. `N37` is decided by a closed set, a rank over side automata that parse runs of 1s mod 3
with the two-run frontier exempt (`Utmost/Exempt.lean`), and a hand proof that every exempt
configuration halts, through a map on base-3 digits. `N34Decided` proves that #34's
nested scans terminate and the sequence of visits descends, and applies #28's simulation
to the resulting decider. `N22.Decided` proves termination by pairing D and C returns
and bounding indices of successive probes. `N23.Decided` uses a trace of nested calls to bound
the weight of successive words at the left end. `N26.Decided` uses binary descent after
stripping pairs and a bound on restarts. `N27.Decided` proves that at most five consecutive
returns preserve the number of odd runs. `N30.Decided` uses the first even gap
and a separate induction for odd gaps. `N31.Decided` puts its scans and left continuation
on `Utmost.Calls` and ranks restarts at the frontier by a weighted automaton on
alternating stretches. `N36.Decided` uses one six-state weight both for nested
scans and, with a final bonus, for pairs of returns.
`N38.Example` gives a reduction to pairs of returns on three digits
and a witness with 24 returns. The paired iteration is open.
`N42.Digits` reduces #42 to a restart iteration on two digits.
`N42.Blocks` proves that its number of restarts is unbounded. Termination is open.
`N43.Exact` reduces the remaining iteration to jumps on digits.
`N43.Witness` certifies 25 consecutive jumps. This case is still open.
`N48.Decided` and `N49.Decided` share a proof by stripping
a growing gap and following the passes of the suffix.
`N50.Decided` reads 011 in one operation to bound a stack of nested calls.
`N53.Decided` verifies a finite prefix cover leading to a repeating 49-bit prefix.
`N54.Decided` strips copies of `10000` and proves the growth law
of a repeating family. `N55.Decided` bounds a weight on finite compositions of passes.
`N56.Decided` proves termination of two iterations by induction
on the input word. `N57.Decided` uses stabilization of inverse images
after 84 passes. `N65.Decided` handles a family of gliders
with arbitrarily many repeated blocks. The modules are in the repository, under
`Decidability/M4N2/Narrow/`; the unconditional theorems are listed in
`decidability/data/4x2-narrow2-proved.tsv`.
-/

#print axioms Decidability.M4N2.Narrow.N22.decider
#print axioms Decidability.M4N2.Narrow.N22.decided
#print axioms Decidability.M4N2.Narrow.N23.decider
#print axioms Decidability.M4N2.Narrow.N23.decided
#print axioms Decidability.M4N2.Narrow.N26.decider
#print axioms Decidability.M4N2.Narrow.N26.decided
#print axioms Decidability.M4N2.Narrow.N27.Scan.cert
#print axioms Decidability.M4N2.Narrow.N27.Clean.realize
#print axioms Decidability.M4N2.Narrow.N27.sharp
#print axioms Decidability.M4N2.Narrow.N27.code_eq
#print axioms Decidability.M4N2.Narrow.N27.decider
#print axioms Decidability.M4N2.Narrow.N27.decided
#print axioms Decidability.M4N2.Narrow.N30.decider
#print axioms Decidability.M4N2.Narrow.N30.decided
#print axioms Decidability.M4N2.Narrow.N31.decider
#print axioms Decidability.M4N2.Narrow.N31.decided
#print axioms Decidability.M4N2.Narrow.N36.Scan.bound
#print axioms Decidability.M4N2.Narrow.N36.Scan.drop
#print axioms Decidability.M4N2.Narrow.N36.scans
#print axioms Decidability.M4N2.Narrow.N36.visits
#print axioms Decidability.M4N2.Narrow.N36.perpetual_sound
#print axioms Decidability.M4N2.Narrow.N36.frontier
#print axioms Decidability.M4N2.Narrow.N36.code_eq
#print axioms Decidability.M4N2.Narrow.N36.decider
#print axioms Decidability.M4N2.Narrow.N36.decided
#print axioms Decidability.M4N2.Narrow.N37.decided
#print axioms Decidability.M4N2.Narrow.N34.decider
#print axioms Decidability.M4N2.Narrow.N34.decided
#print axioms Decidability.M4N2.Narrow.N28.decide28
#print axioms Decidability.M4N2.Narrow.N28.decided
#print axioms Decidability.M4N2.Narrow.N54.glide
#print axioms Decidability.M4N2.Narrow.N54.perpetual_sound
#print axioms Decidability.M4N2.Narrow.N54.frontier
#print axioms Decidability.M4N2.Narrow.N54.code_eq
#print axioms Decidability.M4N2.Narrow.DScan.Growing.through
#print axioms Decidability.M4N2.Narrow.N49.total
#print axioms Decidability.M4N2.Narrow.N49.code_eq
#print axioms Decidability.M4N2.Narrow.N48.returns
#print axioms Decidability.M4N2.Narrow.N48.frontier
#print axioms Decidability.M4N2.Narrow.N48.code_eq
#print axioms Decidability.M4N2.Narrow.N48.decider
#print axioms Decidability.M4N2.Narrow.N48.decided
#print axioms Decidability.M4N2.Narrow.N49.decider
#print axioms Decidability.M4N2.Narrow.N49.decided
#print axioms Decidability.M4N2.Narrow.N50.blockCost
#print axioms Decidability.M4N2.Narrow.N50.total
#print axioms Decidability.M4N2.Narrow.N50.terminates
#print axioms Decidability.M4N2.Narrow.N50.code_eq
#print axioms Decidability.M4N2.Narrow.N50.decider
#print axioms Decidability.M4N2.Narrow.N50.decided
#print axioms Decidability.M4N2.Narrow.N53.hits
#print axioms Decidability.M4N2.Narrow.N53.wall_step
#print axioms Decidability.M4N2.Narrow.N53.scans
#print axioms Decidability.M4N2.Narrow.N53.code_eq
#print axioms Decidability.M4N2.Narrow.N53.decider
#print axioms Decidability.M4N2.Narrow.N53.decided
#print axioms Decidability.M4N2.Narrow.N54.decider
#print axioms Decidability.M4N2.Narrow.N54.decided
#print axioms Decidability.M4N2.Narrow.N55.pair
#print axioms Decidability.M4N2.Narrow.N55.safe
#print axioms Decidability.M4N2.Narrow.N55.pass_sound
#print axioms Decidability.M4N2.Narrow.N55.code_eq
#print axioms Decidability.M4N2.Narrow.N55.decider
#print axioms Decidability.M4N2.Narrow.N55.decided
#print axioms Decidability.M4N2.Narrow.N56.safe
#print axioms Decidability.M4N2.Narrow.N56.pass_sound
#print axioms Decidability.M4N2.Narrow.N56.code_eq
#print axioms Decidability.M4N2.Narrow.N56.decider
#print axioms Decidability.M4N2.Narrow.N56.decided
#print axioms Decidability.M4N2.Narrow.N57.checked
#print axioms Decidability.M4N2.Narrow.N57.sharp
#print axioms Decidability.M4N2.Narrow.N57.infinite_step
#print axioms Decidability.M4N2.Narrow.N57.code_eq
#print axioms Decidability.M4N2.Narrow.N57.decider
#print axioms Decidability.M4N2.Narrow.N57.decided
#print axioms Decidability.M4N2.Narrow.N65.decider
#print axioms Decidability.M4N2.Narrow.N65.decided

#print axioms Decidability.M4N2.Narrow.N42.total
#print axioms Decidability.M4N2.Narrow.N42.frontier
#print axioms Decidability.M4N2.Narrow.N42.code_eq
#print axioms Decidability.M4N2.Narrow.N42.termination_iff
#print axioms Decidability.M4N2.Narrow.N42.decider
#print axioms Decidability.M4N2.Narrow.N42.decided_of_digits
#print axioms Decidability.M4N2.Narrow.N42.emit
#print axioms Decidability.M4N2.Narrow.N42.unbounded

#print axioms Decidability.M4N2.Narrow.N43.perpetual_sound
#print axioms Decidability.M4N2.Narrow.N43.total
#print axioms Decidability.M4N2.Narrow.N43.decider
#print axioms Decidability.M4N2.Narrow.N43.decided_of_digits
#print axioms Decidability.M4N2.Narrow.N43.remaining_iff
#print axioms Decidability.M4N2.Narrow.N43.change
#print axioms Decidability.M4N2.Narrow.N43.grow
#print axioms Decidability.M4N2.Narrow.N43.shorter
#print axioms Decidability.M4N2.Narrow.N43.wall_step
#print axioms Decidability.M4N2.Narrow.N43.twentyFive

#print axioms Decidability.M4N2.BDScan.period
#print axioms Decidability.M4N2.BDScan.perpetual_sound
#print axioms Decidability.M4N2.BDScan.total
#print axioms Decidability.M4N2.BDScan.decided19
#print axioms Decidability.M4N2.BDScan.decided38
#print axioms Decidability.M4N2.Narrow.N38.paired
#print axioms Decidability.M4N2.Narrow.N38.project
#print axioms Decidability.M4N2.Narrow.N38.step_sound
#print axioms Decidability.M4N2.Narrow.N38.remaining_iff
#print axioms Decidability.M4N2.Narrow.N38.deciderOfDigits
#print axioms Decidability.M4N2.Narrow.N38.decided_of_digits
#print axioms Decidability.M4N2.Narrow.N38.twentyFour
#print axioms Decidability.M4N2.Narrow.N38.twelve
#print axioms Decidability.M4N2.Narrow.N38.eleven_normal
#print axioms Decidability.M4N2.Narrow.N38.time
