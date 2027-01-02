import Decidability.M4N2.Gliders.T19M7.Control.T19Automata
import Decidability.M4N2.Gliders.T19M7.Control.T19Lookup
import Decidability.M4N2.Gliders.T19M7.Control.T19Watch
import Decidability.M4N2.Gliders.T19M7.Fibonacci.TriFibPair
import Decidability.M4N2.Gliders.T19M7.Fixed.TriFixedForm
import Decidability.M4N2.Gliders.T19M7.Fixed.TriResidueUnique
import Decidability.M4N2.Gliders.T19M7.Iteration.TriWholeZero
import Decidability.M4N2.Gliders.T19M7.Rational.TriFractionPrefix
import Decidability.M4N2.Gliders.T19M7.Readers.TriEmitRun
import Decidability.M4N2.Gliders.T19M7.Readers.TriResponse
import Decidability.M4N2.Gliders.T19M7.Readers.TriSelect
import Decidability.M4N2.Gliders.T19M7.Seeds.TriSeedWild
import Decidability.M4N2.Gliders.T19M7.Shared.T19Far
import Decidability.M4N2.Gliders.T19M7.Shared.T19Level
import Decidability.M4N2.Gliders.T19M7.Shared.T19Relay
import Decidability.M4N2.Gliders.T19M7.Tiles.M7Pass
import Decidability.M4N2.Gliders.T19M7.Tiles.M7Tree
import Decidability.M4N2.Gliders.T19M7.Trits.TriTen
import Decidability.M4N2.Gliders.T19M7.Windows.TriBandCount
import Decidability.M4N2.Gliders.T19M7.Words.Permutation
import Decidability.M4N2.Gliders.T19M7.Words.T19Gate

/-!
# T19 and M7 on finite tapes

Build with `lake build Decidability.M4N2.Gliders.T19M7`. The roadmap,
equations and independent numerical checks are under
`decidability/docket4x2/t19m7/`. Both machines remain open.

`Double` and `Double.Seven` give two-way reductions for arbitrary starts.
`Depth` and `Lap` supply conditional deciders using bounded prefixes.
The open hypotheses are not assumptions of the other equivalences.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power

#print axioms Live.decided
#print axioms Live.checks_of_decided
#print axioms Control.all_maps
#print axioms Timer.arbitrary
#print axioms Double.total
#print axioms Double.decided
#print axioms Double.of_decided
#print axioms Double.Seven.B
#print axioms Double.Seven.physical
#print axioms Double.Seven.decided
#print axioms Double.Seven.of_decided

namespace Neg.Tri

#print axioms Joint.decided19
#print axioms Joint.decided7
#print axioms Suffix.extend
#print axioms Online.iff_accept
#print axioms Emit.both
#print axioms Stack.arithmetic_iff
#print axioms Stack.all_iff_scan

#print axioms Lap.periodic_iff
#print axioms Lap.stops_iff
#print axioms Lap.decided
#print axioms ShortFixed.classify
#print axioms After.cycle_iff
#print axioms Seed.possible_iff
#print axioms Timer.machine
#print axioms Fraction.odd_iff
#print axioms Fraction.short_delta

#print axioms Depth.witness_iff
#print axioms Depth.reg_iff
#print axioms Depth.plain_iff
#print axioms Depth.recurrence
#print axioms Depth.all_limited
#print axioms Depth.solveAll
#print axioms Depth.decided
#print axioms Zeck.steps_drop
#print axioms Zeck.read_drop
#print axioms Zeck.twin_iff

end Neg.Tri
end Decidability.M4N2.Gliders.Scan.T19.Power
