import Decidability.M4N2.Counters.NestedAT2Abs

/-!
# AT2: the patterns of the 1-ending half

Gemini's proof of the 1-ending half (`decidability/docket4x2/at2/neon/prove_o1.py`) closes, in
turn, a chain of suffixes against the cycler core and the suffixes before them. Here the chain is
the same up to its middle; past it, each of Gemini's identities (Corollary B, Links 1, 2, 4, 5,
6) is replaced by a direct closure, which the truncation of `closeT` makes cheap: `0^5 1 00 111`
closes on its own (patterns cut to 28 cells), so Theorem A and Corollary B are not needed. Only
`0^7 1` keeps its identity (`F^2(X 0^7 1) = G^3(X) 000 1 00 111`), since its direct closure costs
about six times all the others together.

`decidability/docket4x2/at2/lean_gen.py o1` recomputes the chain, with the smallest cut of each
closure and its count of abstraction calls. `K i` is the set known to stop after the `i`-th
pattern. Patterns are nearest cell first; the doc
comment of each gives it in tape order.
-/

namespace Decidability.M4N2.Counters.NestedAT2

/-- `000000100111` (tape order) -/
def s1 : List Bool := [true, true, true, false, false, true, false, false, false, false, false, false]

/-- `0000001001` (tape order) -/
def s2 : List Bool := [true, false, false, true, false, false, false, false, false, false]

/-- `111000100111` (tape order) -/
def s3 : List Bool := [true, true, true, false, false, true, false, false, false, true, true, true]

/-- `1000100111` (tape order) -/
def s4 : List Bool := [true, true, true, false, false, true, false, false, false, true]

/-- `00000001` (tape order) -/
def g71 : List Bool := [true, false, false, false, false, false, false, false]

/-- `001111` (tape order) -/
def z14 : List Bool := [true, true, true, true, false, false]

/-- `11111` (tape order) -/
def p1 : List Bool := [true, true, true, true, true]

/-- `001100000100111` (tape order) -/
def p2 : List Bool := [true, true, true, false, false, true, false, false, false, false, false, true, true, false, false]

/-- `1000100111001001` (tape order) -/
def p3 : List Bool := [true, false, false, true, false, false, true, true, true, false, false, true, false, false, false, true]

/-- `100000100111001001` (tape order) -/
def p4 : List Bool := [true, false, false, true, false, false, true, true, true, false, false, true, false, false, false, false, false, true]

/-- `00000100111` (tape order) -/
def s5 : List Bool := [true, true, true, false, false, true, false, false, false, false, false]

/-- `000000100111001001` (tape order) -/
def cb : List Bool := [true, false, false, true, false, false, true, true, true, false, false, true, false, false, false, false, false, false]

/-- `00110011` (tape order) -/
def l1 : List Bool := [true, true, false, false, true, true, false, false]

/-- `0000100111001001` (tape order) -/
def l2 : List Bool := [true, false, false, true, false, false, true, true, true, false, false, true, false, false, false, false]

/-- `0000100111` (tape order) -/
def l3 : List Bool := [true, true, true, false, false, true, false, false, false, false]

/-- `0011` (tape order) -/
def l4 : List Bool := [true, true, false, false]

/-- `00111` (tape order) -/
def l5 : List Bool := [true, true, true, false, false]

/-- `1` (tape order) -/
def l6 : List Bool := [true]

/-- The cycler core `cf0`, then the patterns in turn. -/
def K0 : PT := pfx cf0 .all

def K1 : PT := K0.union (pfx s1 .all)

def K2 : PT := K1.union (pfx s2 .all)

def K3 : PT := K2.union (pfx s3 .all)

def K4 : PT := K3.union (pfx s4 .all)

def K5 : PT := K4.union (pfx g71 .all)

def K6 : PT := K5.union (pfx z14 .all)

def K7 : PT := K6.union (pfx p1 .all)

def K8 : PT := K7.union (pfx p2 .all)

def K9 : PT := K8.union (pfx p3 .all)

def K10 : PT := K9.union (pfx p4 .all)

def K11 : PT := K10.union (pfx s5 .all)

def K12 : PT := K11.union (pfx cb .all)

def K13 : PT := K12.union (pfx l1 .all)

def K14 : PT := K13.union (pfx l2 .all)

def K15 : PT := K14.union (pfx l3 .all)

def K16 : PT := K15.union (pfx l4 .all)

def K17 : PT := K16.union (pfx l5 .all)

def K18 : PT := K17.union (pfx l6 .all)

end Decidability.M4N2.Counters.NestedAT2
