import Decidability.M4N2.Counters.NestedAT2Exc

/-!
# AT2: how the patterns of `U` are split, per class

For each class `c` of `t` (`cls`), every `U` that ends in `1` is covered by a pattern of
`leavesC c` or is one of the words `innerC c` (`cov`, checked in `NestedAT2O2Ca`). The patterns were
found by splitting `1` at its far end until each one's excursion closes
(`decidability/docket4x2/at2/lean_gen.py o2 --emit`); the words of `innerC c` are where the split
stopped short, and on each of them the class's word is a halt. Patterns nearest cell first.
-/

namespace Decidability.M4N2.Counters.NestedAT2

/-- Class 0 (`t1`): 3 patterns. -/
def leaves0 : List (List Bool) := [
    [true, true],
    [true, false, false],
    [true, false, true]]

/-- Class 0 (`t1`): 2 short words. -/
def inner0 : List (List Bool) := [
    [true],
    [true, false]]

/-- Class 1 (`t2`): 3 patterns. -/
def leaves1 : List (List Bool) := [
    [true, true],
    [true, false, false],
    [true, false, true]]

/-- Class 1 (`t2`): 2 short words. -/
def inner1 : List (List Bool) := [
    [true],
    [true, false]]

/-- Class 2 (`k0`): 3 patterns. -/
def leaves2 : List (List Bool) := [
    [true, true],
    [true, false, false],
    [true, false, true]]

/-- Class 2 (`k0`): 2 short words. -/
def inner2 : List (List Bool) := [
    [true],
    [true, false]]

/-- Class 3 (`k1`): 83 patterns. -/
def leaves3 : List (List Bool) := [
    [true, true],
    [true, false, true],
    [true, false, false, false],
    [true, false, false, true, false, true],
    [true, false, false, true, true, false],
    [true, false, false, true, false, false, false],
    [true, false, false, true, true, true, true],
    [true, false, false, true, true, true, false, true],
    [true, false, false, true, false, false, true, false, true],
    [true, false, false, true, false, false, true, true, true],
    [true, false, false, true, true, true, false, false, false],
    [true, false, false, true, false, false, true, false, false, true],
    [true, false, false, true, false, false, true, true, false, false, true],
    [true, false, false, true, false, false, true, true, false, true, true],
    [true, false, false, true, true, true, false, false, true, false, true],
    [true, false, false, true, true, true, false, false, true, true, true],
    [true, false, false, true, false, false, true, false, false, false, false, false],
    [true, false, false, true, false, false, true, true, false, true, false, true],
    [true, false, false, true, true, true, false, false, true, false, false, true],
    [true, false, false, true, false, false, true, false, false, false, false, true, true],
    [true, false, false, true, false, false, true, false, false, false, true, false, true],
    [true, false, false, true, false, false, true, false, false, false, true, true, true],
    [true, false, false, true, false, false, true, true, false, false, false, false, true],
    [true, false, false, true, false, false, true, true, false, false, false, true, true],
    [true, false, false, true, false, false, true, true, false, true, false, false, false],
    [true, false, false, true, true, true, false, false, true, false, false, false, true],
    [true, false, false, true, true, true, false, false, true, true, false, false, false],
    [true, false, false, true, true, true, false, false, true, true, false, false, true],
    [true, false, false, true, false, false, true, false, false, false, false, true, false, true],
    [true, false, false, true, false, false, true, false, false, false, true, true, false, false],
    [true, false, false, true, false, false, true, true, false, false, false, false, false, false],
    [true, false, false, true, false, false, true, true, false, false, false, true, false, true],
    [true, false, false, true, false, false, true, true, false, true, false, false, true, true],
    [true, false, false, true, true, true, false, false, true, true, false, true, false, true],
    [true, false, false, true, true, true, false, false, true, true, false, true, true, true],
    [true, false, false, true, false, false, true, false, false, false, false, true, false, false, false],
    [true, false, false, true, false, false, true, false, false, false, false, true, false, false, true],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, false, false],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, false, true],
    [true, false, false, true, false, false, true, false, false, false, true, true, false, true, false],
    [true, false, false, true, false, false, true, false, false, false, true, true, false, true, true],
    [true, false, false, true, false, false, true, true, false, false, false, false, false, true, false],
    [true, false, false, true, false, false, true, true, false, false, false, false, false, true, true],
    [true, false, false, true, false, false, true, true, false, false, false, true, false, false, false],
    [true, false, false, true, false, false, true, true, false, true, false, false, true, false, false],
    [true, false, false, true, false, false, true, true, false, true, false, false, true, false, true],
    [true, false, false, true, true, true, false, false, true, false, false, false, false, false, false],
    [true, false, false, true, true, true, false, false, true, false, false, false, false, false, true],
    [true, false, false, true, true, true, false, false, true, true, false, true, false, false, true],
    [true, false, false, true, true, true, false, false, true, true, false, true, true, false, false],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, false, true],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, true, true],
    [true, false, false, true, false, false, true, true, false, false, false, true, false, false, true, true],
    [true, false, false, true, true, true, false, false, true, false, false, false, false, true, false, true],
    [true, false, false, true, true, true, false, false, true, false, false, false, false, true, true, true],
    [true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, true],
    [true, false, false, true, true, true, false, false, true, true, false, true, true, false, true, true],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, false, false, true],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, true, false, false],
    [true, false, false, true, false, false, true, true, false, false, false, true, false, false, true, false, true],
    [true, false, false, true, true, true, false, false, true, false, false, false, false, true, false, false, true],
    [true, false, false, true, true, true, false, false, true, false, false, false, false, true, true, false, false],
    [true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, false, false],
    [true, false, false, true, true, true, false, false, true, true, false, true, true, false, true, false, true],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, false, false, false, true],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, true, false, true, true],
    [true, false, false, true, false, false, true, true, false, false, false, true, false, false, true, false, false, false],
    [true, false, false, true, true, true, false, false, true, false, false, false, false, true, false, false, false, false],
    [true, false, false, true, true, true, false, false, true, false, false, false, false, true, false, false, false, true],
    [true, false, false, true, true, true, false, false, true, false, false, false, false, true, true, false, true, false],
    [true, false, false, true, true, true, false, false, true, false, false, false, false, true, true, false, true, true],
    [true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, false, true, false],
    [true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, false, true, true],
    [true, false, false, true, true, true, false, false, true, true, false, true, true, false, true, false, false, false],
    [true, false, false, true, true, true, false, false, true, true, false, true, true, false, true, false, false, true],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, false, false, false, false, false],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, true, false, true, false, true],
    [true, false, false, true, false, false, true, true, false, false, false, true, false, false, true, false, false, true, false],
    [true, false, false, true, false, false, true, true, false, false, false, true, false, false, true, false, false, true, true],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, false, false, false, false, true, false],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, false, false, false, false, true, true],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, true, false, true, false, false, false],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, true, false, true, false, false, true]]

/-- Class 3 (`k1`): 82 short words. -/
def inner3 : List (List Bool) := [
    [true],
    [true, false],
    [true, false, false],
    [true, false, false, true],
    [true, false, false, true, false],
    [true, false, false, true, true],
    [true, false, false, true, false, false],
    [true, false, false, true, true, true],
    [true, false, false, true, false, false, true],
    [true, false, false, true, true, true, false],
    [true, false, false, true, false, false, true, false],
    [true, false, false, true, false, false, true, true],
    [true, false, false, true, true, true, false, false],
    [true, false, false, true, false, false, true, false, false],
    [true, false, false, true, false, false, true, true, false],
    [true, false, false, true, true, true, false, false, true],
    [true, false, false, true, false, false, true, false, false, false],
    [true, false, false, true, false, false, true, true, false, false],
    [true, false, false, true, false, false, true, true, false, true],
    [true, false, false, true, true, true, false, false, true, false],
    [true, false, false, true, true, true, false, false, true, true],
    [true, false, false, true, false, false, true, false, false, false, false],
    [true, false, false, true, false, false, true, false, false, false, true],
    [true, false, false, true, false, false, true, true, false, false, false],
    [true, false, false, true, false, false, true, true, false, true, false],
    [true, false, false, true, true, true, false, false, true, false, false],
    [true, false, false, true, true, true, false, false, true, true, false],
    [true, false, false, true, false, false, true, false, false, false, false, true],
    [true, false, false, true, false, false, true, false, false, false, true, false],
    [true, false, false, true, false, false, true, false, false, false, true, true],
    [true, false, false, true, false, false, true, true, false, false, false, false],
    [true, false, false, true, false, false, true, true, false, false, false, true],
    [true, false, false, true, false, false, true, true, false, true, false, false],
    [true, false, false, true, true, true, false, false, true, false, false, false],
    [true, false, false, true, true, true, false, false, true, true, false, false],
    [true, false, false, true, true, true, false, false, true, true, false, true],
    [true, false, false, true, false, false, true, false, false, false, false, true, false],
    [true, false, false, true, false, false, true, false, false, false, true, false, false],
    [true, false, false, true, false, false, true, false, false, false, true, true, false],
    [true, false, false, true, false, false, true, true, false, false, false, false, false],
    [true, false, false, true, false, false, true, true, false, false, false, true, false],
    [true, false, false, true, false, false, true, true, false, true, false, false, true],
    [true, false, false, true, true, true, false, false, true, false, false, false, false],
    [true, false, false, true, true, true, false, false, true, true, false, true, false],
    [true, false, false, true, true, true, false, false, true, true, false, true, true],
    [true, false, false, true, false, false, true, false, false, false, false, true, false, false],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, false],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true],
    [true, false, false, true, false, false, true, false, false, false, true, true, false, true],
    [true, false, false, true, false, false, true, true, false, false, false, false, false, true],
    [true, false, false, true, false, false, true, true, false, false, false, true, false, false],
    [true, false, false, true, false, false, true, true, false, true, false, false, true, false],
    [true, false, false, true, true, true, false, false, true, false, false, false, false, false],
    [true, false, false, true, true, true, false, false, true, false, false, false, false, true],
    [true, false, false, true, true, true, false, false, true, true, false, true, false, false],
    [true, false, false, true, true, true, false, false, true, true, false, true, true, false],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, false],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, true],
    [true, false, false, true, false, false, true, true, false, false, false, true, false, false, true],
    [true, false, false, true, true, true, false, false, true, false, false, false, false, true, false],
    [true, false, false, true, true, true, false, false, true, false, false, false, false, true, true],
    [true, false, false, true, true, true, false, false, true, true, false, true, false, false, false],
    [true, false, false, true, true, true, false, false, true, true, false, true, true, false, true],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, false, false],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, true, false],
    [true, false, false, true, false, false, true, true, false, false, false, true, false, false, true, false],
    [true, false, false, true, true, true, false, false, true, false, false, false, false, true, false, false],
    [true, false, false, true, true, true, false, false, true, false, false, false, false, true, true, false],
    [true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, false],
    [true, false, false, true, true, true, false, false, true, true, false, true, true, false, true, false],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, false, false, false],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, true, false, true],
    [true, false, false, true, false, false, true, true, false, false, false, true, false, false, true, false, false],
    [true, false, false, true, true, true, false, false, true, false, false, false, false, true, false, false, false],
    [true, false, false, true, true, true, false, false, true, false, false, false, false, true, true, false, true],
    [true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, false, true],
    [true, false, false, true, true, true, false, false, true, true, false, true, true, false, true, false, false],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, false, false, false, false],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, true, false, true, false],
    [true, false, false, true, false, false, true, true, false, false, false, true, false, false, true, false, false, true],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, false, false, false, false, true],
    [true, false, false, true, false, false, true, false, false, false, true, false, false, true, true, false, true, false, false]]

/-- Class 4 (`k2`): 3 patterns. -/
def leaves4 : List (List Bool) := [
    [true, true],
    [true, false, false],
    [true, false, true]]

/-- Class 4 (`k2`): 2 short words. -/
def inner4 : List (List Bool) := [
    [true],
    [true, false]]

/-- Class 5 (`k3`): 48 patterns. -/
def leaves5 : List (List Bool) := [
    [true, true],
    [true, false, true],
    [true, false, false, false],
    [true, false, false, true, false, true],
    [true, false, false, true, true, false],
    [true, false, false, true, false, false, false],
    [true, false, false, true, true, true, false, true],
    [true, false, false, true, true, true, true, true],
    [true, false, false, true, false, false, true, false, true],
    [true, false, false, true, false, false, true, true, false],
    [true, false, false, true, false, false, true, true, true],
    [true, false, false, true, true, true, true, false, false],
    [true, false, false, true, false, false, true, false, false, false],
    [true, false, false, true, false, false, true, false, false, true],
    [true, false, false, true, true, true, false, false, false, true],
    [true, false, false, true, true, true, true, false, true, true],
    [true, false, false, true, true, true, false, false, false, false, false],
    [true, false, false, true, true, true, false, false, true, false, false],
    [true, false, false, true, true, true, false, false, true, false, true],
    [true, false, false, true, true, true, false, false, true, true, false],
    [true, false, false, true, true, true, true, false, true, false, true],
    [true, false, false, true, true, true, false, false, false, false, true, true],
    [true, false, false, true, true, true, false, false, true, true, true, true],
    [true, false, false, true, true, true, true, false, true, false, false, false],
    [true, false, false, true, true, true, false, false, false, false, true, false, true],
    [true, false, false, true, true, true, false, false, true, true, true, false, true],
    [true, false, false, true, true, true, false, false, false, false, true, false, false, false],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, false],
    [true, false, false, true, true, true, true, false, true, false, false, true, false, true],
    [true, false, false, true, true, true, true, false, true, false, false, true, true, false],
    [true, false, false, true, true, true, true, false, true, false, false, true, true, true],
    [true, false, false, true, true, true, false, false, false, false, true, false, false, true, true],
    [true, false, false, true, true, true, true, false, true, false, false, true, false, false, false],
    [true, false, false, true, true, true, true, false, true, false, false, true, false, false, true],
    [true, false, false, true, true, true, false, false, false, false, true, false, false, true, false, false],
    [true, false, false, true, true, true, false, false, false, false, true, false, false, true, false, true],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, false, true],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, false, false, true],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, false, false],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, false, false, false, true],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, false, true, true],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, false, false, false, false, false],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, false, true, false, true],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, false, false, false, false, true, false],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, false, false, false, false, true, true],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, false, true, false, false, false],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, false, true, false, false, true]]

/-- Class 5 (`k3`): 47 short words. -/
def inner5 : List (List Bool) := [
    [true],
    [true, false],
    [true, false, false],
    [true, false, false, true],
    [true, false, false, true, false],
    [true, false, false, true, true],
    [true, false, false, true, false, false],
    [true, false, false, true, true, true],
    [true, false, false, true, false, false, true],
    [true, false, false, true, true, true, false],
    [true, false, false, true, true, true, true],
    [true, false, false, true, false, false, true, false],
    [true, false, false, true, false, false, true, true],
    [true, false, false, true, true, true, false, false],
    [true, false, false, true, true, true, true, false],
    [true, false, false, true, false, false, true, false, false],
    [true, false, false, true, true, true, false, false, false],
    [true, false, false, true, true, true, false, false, true],
    [true, false, false, true, true, true, true, false, true],
    [true, false, false, true, true, true, false, false, false, false],
    [true, false, false, true, true, true, false, false, true, false],
    [true, false, false, true, true, true, false, false, true, true],
    [true, false, false, true, true, true, true, false, true, false],
    [true, false, false, true, true, true, false, false, false, false, true],
    [true, false, false, true, true, true, false, false, true, true, true],
    [true, false, false, true, true, true, true, false, true, false, false],
    [true, false, false, true, true, true, false, false, false, false, true, false],
    [true, false, false, true, true, true, false, false, true, true, true, false],
    [true, false, false, true, true, true, true, false, true, false, false, true],
    [true, false, false, true, true, true, false, false, false, false, true, false, false],
    [true, false, false, true, true, true, false, false, true, true, true, false, false],
    [true, false, false, true, true, true, true, false, true, false, false, true, false],
    [true, false, false, true, true, true, true, false, true, false, false, true, true],
    [true, false, false, true, true, true, false, false, false, false, true, false, false, true],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true],
    [true, false, false, true, true, true, true, false, true, false, false, true, false, false],
    [true, false, false, true, true, true, false, false, false, false, true, false, false, true, false],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, false],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, true],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, false, false],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, false],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, false, false, false],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, false, true],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, false, false, false, false],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, false, true, false],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, false, false, false, false, true],
    [true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, false, true, false, false]]

/-- Class 6 (`k4`): 3 patterns. -/
def leaves6 : List (List Bool) := [
    [true, true],
    [true, false, false],
    [true, false, true]]

/-- Class 6 (`k4`): 2 short words. -/
def inner6 : List (List Bool) := [
    [true],
    [true, false]]

/-- Class 7 (`k5`): 3 patterns. -/
def leaves7 : List (List Bool) := [
    [true, true],
    [true, false, false],
    [true, false, true]]

/-- Class 7 (`k5`): 2 short words. -/
def inner7 : List (List Bool) := [
    [true],
    [true, false]]

def leavesC : Nat → List (List Bool)
  | 0 => leaves0 | 1 => leaves1 | 2 => leaves2 | 3 => leaves3
  | 4 => leaves4 | 5 => leaves5 | 6 => leaves6 | _ => leaves7

def innerC : Nat → List (List Bool)
  | 0 => inner0 | 1 => inner1 | 2 => inner2 | 3 => inner3
  | 4 => inner4 | 5 => inner5 | 6 => inner6 | _ => inner7

end Decidability.M4N2.Counters.NestedAT2
