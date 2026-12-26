import Utmost.GeneraToGrill.Program

/-!
# Genera Tag to Grill Tag: one symbol

What a symbol's block appends when it is read, in each encoding, at a
pointer where a half of the program starts (`out_encE`, `out_encL`,
`out_encR`), and that it is dead when read `3 a` late (`dead_core`,
`dead_encL`, `dead_encR`).

In every block the variable grills start at an odd offset, so their ones are
read at even pointers and append single zeros. The fixed grills, of seven
ones in Encoding E and three in Encodings L and R, start at an even offset
and are read at the listed runs.

The program is any `rs` that fits (`Fit G rs`, `Program.lean`): `runs G`, or
`runs G` with run 1 lengthened (`Pad.lean`).
-/

namespace Utmost.GeneraToGrill

open GrillTag

variable {k : Nat}

/-! ## Grills -/

/-- A grill that starts at an odd pointer appends a zero for each of its
    ones. -/
theorem out_grill_odd {G : Genera k} {rs : List Nat} (hrs : Fit G rs) (n : Nat) {p : Nat}
    (hp : p % 2 = 1) : out rs (grill n) p = zeros n :=
  out_grill_dead _ n p fun _ _ => hrs.even (by omega)

theorem dead_grill_odd {G : Genera k} {rs : List Nat} (hrs : Fit G rs) (n : Nat) {p : Nat}
    (hp : p % 2 = 1) : Dead rs (grill n) p :=
  dead_grill _ n p fun _ _ => hrs.even (by omega)

/-- A grill that ends within `4 a` of the start of a block that is read
    `3 a` late. -/
theorem dead_grill_shift {G : Genera k} {rs : List Nat} (hrs : Fit G rs) {P : Nat} {pos : Bool}
    (hP : P % (14 * unit k) = ph k pos + 3 * unit k) (n : Nat) {p j : Nat} (hp : p = P + j)
    (hj : j + 2 * n < 4 * unit k) : Dead rs (grill n) p := by
  subst hp
  apply dead_grill
  intro i hi
  rw [show P + j + 2 * i + 1 = P + (j + 2 * i + 1) by omega]
  exact hrs.shift hP (by omega)

/-! ## The listed runs, by pointer -/

theorem runAt_R {G : Genera k} {rs : List Nat} (hrs : Fit G rs) {P : Nat} {pos : Bool}
    (hP : P % (14 * unit k) = ph k pos) {y r : Nat} (hy : y < k) (hr : r < 28) (q : Nat)
    (hq : q = P + (28 * y + 17 + r)) : runAt rs q = fixed (unit k) r := by
  have ha : unit k = 28 * (k + 1) := rfl
  subst hq
  rw [hrs.live hP (by omega) (by omega)]
  exact half_R G pos hy hr rfl

theorem runAt_L {G : Genera k} {rs : List Nat} (hrs : Fit G rs) {P : Nat} {pos : Bool}
    (hP : P % (14 * unit k) = ph k pos) {y r : Nat} (hy : y < k) (hr : r < 28) (q : Nat)
    (hq : q = P + (unit k + 28 * y + 13 + r)) : runAt rs q = fixed (unit k) r := by
  have ha : unit k = 28 * (k + 1) := rfl
  subst hq
  rw [hrs.live hP (by omega) (by omega)]
  exact half_L G pos hy hr rfl

theorem runAt_E {G : Genera k} {rs : List Nat} (hrs : Fit G rs) {P : Nat} {pos : Bool}
    (hP : P % (14 * unit k) = ph k pos) (y : Fin k) {r : Nat} (hr : r < 14) (q : Nat)
    (hq : q = P + (2 * unit k + 14 * y.val + 3 + r)) :
    runAt rs q = pair G (G.prod y pos) r := by
  have ha : unit k = 28 * (k + 1) := rfl
  have hy := y.isLt
  subst hq
  rw [hrs.live hP (by omega) (by omega)]
  exact half_E G pos y hr rfl

/-- The three ones of Encoding R append Encoding E's three grills. -/
theorem out_grill3_R {G : Genera k} {rs : List Nat} (hrs : Fit G rs) {P : Nat} {pos : Bool}
    (hP : P % (14 * unit k) = ph k pos) (y : Fin k) {p : Nat} (hp : p = P + (28 * y.val + 16)) :
    out rs (grill 3) p = grill (unit k - 3) ++ grill 7 ++ grill (unit k - 4) := by
  have hy := y.isLt
  subst hp
  rw [out_grill3,
    runAt_R hrs hP hy (r := 0) (by omega) (P + (28 * y.val + 16) + 1) (by omega),
    runAt_R hrs hP hy (r := 2) (by omega) (P + (28 * y.val + 16) + 3) (by omega),
    runAt_R hrs hP hy (r := 4) (by omega) (P + (28 * y.val + 16) + 5) (by omega)]
  rfl

/-- The three ones of Encoding L append Encoding E's three grills. -/
theorem out_grill3_L {G : Genera k} {rs : List Nat} (hrs : Fit G rs) {P : Nat} {pos : Bool}
    (hP : P % (14 * unit k) = ph k pos) (y : Fin k) {p : Nat}
    (hp : p = P + (unit k + 28 * y.val + 12)) :
    out rs (grill 3) p = grill (unit k - 3) ++ grill 7 ++ grill (unit k - 4) := by
  have hy := y.isLt
  subst hp
  rw [out_grill3,
    runAt_L hrs hP hy (r := 0) (by omega) (P + (unit k + 28 * y.val + 12) + 1) (by omega),
    runAt_L hrs hP hy (r := 2) (by omega) (P + (unit k + 28 * y.val + 12) + 3) (by omega),
    runAt_L hrs hP hy (r := 4) (by omega) (P + (unit k + 28 * y.val + 12) + 5) (by omega)]
  rfl

/-- The seven ones of Encoding E append the grills of an Encoding L and an
    Encoding R, with a zero between. -/
theorem out_grill7_E {G : Genera k} {rs : List Nat} (hrs : Fit G rs) {P : Nat} {pos : Bool}
    (hP : P % (14 * unit k) = ph k pos) (y : Fin k) {p : Nat}
    (hp : p = P + (2 * unit k + 14 * y.val + 2)) :
    out rs (grill 7) p =
      grill (14 * (G.prod y pos).1.val + 7) ++ grill 3 ++ grill (tail G (G.prod y pos).1) ++
        zeros 1 ++
        grill (14 * (G.prod y pos).2.val + 7) ++ grill 3 ++ grill (tail G (G.prod y pos).2) := by
  subst hp
  rw [out_grill7,
    runAt_E hrs hP y (r := 0) (by omega) (P + (2 * unit k + 14 * y.val + 2) + 1) (by omega),
    runAt_E hrs hP y (r := 2) (by omega) (P + (2 * unit k + 14 * y.val + 2) + 3) (by omega),
    runAt_E hrs hP y (r := 4) (by omega) (P + (2 * unit k + 14 * y.val + 2) + 5) (by omega),
    runAt_E hrs hP y (r := 6) (by omega) (P + (2 * unit k + 14 * y.val + 2) + 7) (by omega),
    runAt_E hrs hP y (r := 8) (by omega) (P + (2 * unit k + 14 * y.val + 2) + 9) (by omega),
    runAt_E hrs hP y (r := 10) (by omega) (P + (2 * unit k + 14 * y.val + 2) + 11) (by omega),
    runAt_E hrs hP y (r := 12) (by omega) (P + (2 * unit k + 14 * y.val + 2) + 13) (by omega)]
  rfl

/-! ## Lengths -/

theorem length_encE (G : Genera k) (y : Fin k) :
    (encE G y).length = if G.odd y then 7 * unit k else 14 * unit k := by
  have ha : unit k = 28 * (k + 1) := rfl
  have hy := y.isLt
  simp only [encE, core, List.length_append, length_zeros, length_grill]
  split <;> omega

theorem length_encL (G : Genera k) (y : Fin k) :
    (encL G y).length = 7 * unit k + 2 * adjust G y := by
  have ha : unit k = 28 * (k + 1) := rfl
  have hy := y.isLt
  simp only [encL, tail, List.length_append, length_zeros, length_grill]
  omega

theorem length_encR (G : Genera k) (y : Fin k) :
    (encR G y).length = 7 * unit k + 2 * adjust G y := by
  have ha : unit k = 28 * (k + 1) := rfl
  have hy := y.isLt
  simp only [encR, tail, List.length_append, length_zeros, length_grill]
  omega

/-! ## What a block appends -/

/-- Encoding E of `y`, read at the position `pos`, appends Encodings L and R
    of the production of `y` at `pos`. -/
theorem out_encE {G : Genera k} {rs : List Nat} (hrs : Fit G rs) (y : Fin k) {P : Nat}
    {pos : Bool} (hP : P % (14 * unit k) = ph k pos) :
    out rs (encE G y) P = encL G (G.prod y pos).1 ++ encR G (G.prod y pos).2 := by
  have ha : unit k = 28 * (k + 1) := rfl
  have hy := y.isLt
  have hPe : P % 2 = 0 := even_of_phase (c := 0) hP rfl
  unfold encE core
  simp only [out_append, out_zeros, List.length_append, length_zeros, length_grill,
    List.nil_append, List.append_nil]
  rw [out_grill_odd hrs (unit k - 3) (by omega), out_grill7_E hrs hP y (by omega),
    out_grill_odd hrs (unit k - 4) (by omega)]
  unfold encL encR
  simp only [List.append_assoc]

/-- Encoding L of `y`, read at either position, appends Encoding E of `y`
    with as many zeros at the end as its last grill has ones. -/
theorem out_encL {G : Genera k} {rs : List Nat} (hrs : Fit G rs) (y : Fin k) {P : Nat}
    {pos : Bool} (hP : P % (14 * unit k) = ph k pos) :
    out rs (encL G y) P = core k y.val (tail G y) := by
  have ha : unit k = 28 * (k + 1) := rfl
  have hy := y.isLt
  have hPe : P % 2 = 0 := even_of_phase (c := 0) hP rfl
  unfold encL core
  simp only [out_append, out_zeros, List.length_append, length_zeros, length_grill,
    List.nil_append]
  rw [out_grill_odd hrs (14 * y.val + 7) (by omega), out_grill3_L hrs hP y (by omega),
    out_grill_odd hrs (tail G y) (by omega)]
  simp only [List.append_assoc]

/-- Encoding R appends the same. -/
theorem out_encR {G : Genera k} {rs : List Nat} (hrs : Fit G rs) (y : Fin k) {P : Nat}
    {pos : Bool} (hP : P % (14 * unit k) = ph k pos) :
    out rs (encR G y) P = core k y.val (tail G y) := by
  have ha : unit k = 28 * (k + 1) := rfl
  have hy := y.isLt
  have hPe : P % 2 = 0 := even_of_phase (c := 0) hP rfl
  unfold encR core
  simp only [out_append, out_zeros, List.length_append, length_zeros, length_grill,
    List.nil_append, List.append_nil]
  rw [out_grill_odd hrs (14 * y.val + 7) (by omega), out_grill3_R hrs hP y (by omega),
    out_grill_odd hrs (tail G y) (by omega)]
  simp only [List.append_assoc]

theorem length_encLR (G : Genera k) (b : Bool) (y : Fin k) :
    (encLR G b y).length = 7 * unit k + 2 * adjust G y := by
  cases b
  · exact length_encL G y
  · exact length_encR G y

theorem out_encLR {G : Genera k} {rs : List Nat} (hrs : Fit G rs) (b : Bool) (y : Fin k)
    {P : Nat} {pos : Bool} (hP : P % (14 * unit k) = ph k pos) :
    out rs (encLR G b y) P = core k y.val (tail G y) := by
  cases b
  · exact out_encL hrs y hP
  · exact out_encR hrs y hP

/-- For a symbol that is not the halt symbol, that is Encoding E. -/
theorem core_tail (G : Genera k) (y : Fin k) (hy : y ≠ G.halt) :
    core k y.val (tail G y) = encE G y := by
  unfold encE tail adjust
  rw [if_neg hy]

/-! ## `3 a` late -/

theorem dead_core {G : Genera k} {rs : List Nat} (hrs : Fit G rs) (y : Fin k) (z : Nat)
    {P : Nat} {pos : Bool} (hP : P % (14 * unit k) = ph k pos + 3 * unit k) :
    Dead rs (core k y.val z) P := by
  have ha : unit k = 28 * (k + 1) := rfl
  have hy := y.isLt
  have hPe : P % 2 = 0 := even_of_phase hP (by omega)
  unfold core
  simp only [dead_append, List.length_append, length_zeros, length_grill]
  exact ⟨⟨⟨⟨dead_zeros .., dead_grill_odd hrs _ (by omega)⟩,
    dead_grill_shift hrs hP 7 (j := 2 * unit k + 14 * y.val + 2) (by omega) (by omega)⟩,
    dead_grill_odd hrs _ (by omega)⟩, dead_zeros ..⟩

theorem dead_encE {G : Genera k} {rs : List Nat} (hrs : Fit G rs) (y : Fin k) {P : Nat}
    {pos : Bool} (hP : P % (14 * unit k) = ph k pos + 3 * unit k) : Dead rs (encE G y) P :=
  dead_core hrs y _ hP

theorem dead_encL {G : Genera k} {rs : List Nat} (hrs : Fit G rs) (y : Fin k) {P : Nat}
    {pos : Bool} (hP : P % (14 * unit k) = ph k pos + 3 * unit k) : Dead rs (encL G y) P := by
  have ha : unit k = 28 * (k + 1) := rfl
  have hy := y.isLt
  have hPe : P % 2 = 0 := even_of_phase hP (by omega)
  unfold encL
  simp only [dead_append, List.length_append, length_zeros, length_grill]
  exact ⟨⟨⟨dead_zeros .., dead_grill_odd hrs _ (by omega)⟩,
    dead_grill_shift hrs hP 3 (j := unit k + 28 * y.val + 12) (by omega) (by omega)⟩,
    dead_grill_odd hrs _ (by omega)⟩

theorem dead_encR {G : Genera k} {rs : List Nat} (hrs : Fit G rs) (y : Fin k) {P : Nat}
    {pos : Bool} (hP : P % (14 * unit k) = ph k pos + 3 * unit k) : Dead rs (encR G y) P := by
  have ha : unit k = 28 * (k + 1) := rfl
  have hy := y.isLt
  have hPe : P % 2 = 0 := even_of_phase hP (by omega)
  unfold encR
  simp only [dead_append, List.length_append, length_zeros, length_grill]
  exact ⟨⟨⟨⟨dead_zeros .., dead_grill_odd hrs _ (by omega)⟩,
    dead_grill_shift hrs hP 3 (j := 28 * y.val + 16) (by omega) (by omega)⟩,
    dead_grill_odd hrs _ (by omega)⟩, dead_zeros ..⟩

theorem dead_encLR {G : Genera k} {rs : List Nat} (hrs : Fit G rs) (b : Bool) (y : Fin k)
    {P : Nat} {pos : Bool} (hP : P % (14 * unit k) = ph k pos + 3 * unit k) :
    Dead rs (encLR G b y) P := by
  cases b
  · exact dead_encL hrs y hP
  · exact dead_encR hrs y hP

/-! ## Where the next block starts -/

/-- After Encoding E: the other half of the program if the width is odd. -/
theorem phase_encE (G : Genera k) (y : Fin k) {P c : Nat} {pos : Bool}
    (hP : P % (14 * unit k) = ph k pos + c) (hc : c < 7 * unit k) :
    (P + (encE G y).length) % (14 * unit k) = ph k (pos ^^ G.odd y) + c := by
  rw [length_encE]
  cases G.odd y with
  | false => rw [Bool.xor_false, if_neg Bool.false_ne_true]; exact phase_add2 hP hc
  | true => rw [Bool.xor_true, if_pos rfl]; exact phase_add hP hc

/-- After Encoding L or R of a symbol that is not the halt symbol: the other
    half of the program. -/
theorem phase_encLR (G : Genera k) (b : Bool) {y : Fin k} (hy : y ≠ G.halt) {P c : Nat}
    {pos : Bool} (hP : P % (14 * unit k) = ph k pos + c) (hc : c < 7 * unit k) :
    (P + (encLR G b y).length) % (14 * unit k) = ph k (!pos) + c := by
  rw [length_encLR]
  unfold adjust
  rw [if_neg hy]
  split
  · rw [show P + (7 * unit k + 2 * 0) = P + 7 * unit k by omega]
    exact phase_add hP hc
  · rw [show P + (7 * unit k + 2 * (7 * unit k)) = P + 21 * unit k by omega]
    exact phase_add3 hP hc

/-- After Encoding L or R of the halt symbol: `3 a` late. -/
theorem phase_encLR_halt (G : Genera k) (b : Bool) {P : Nat} {pos : Bool}
    (hP : P % (14 * unit k) = ph k pos) :
    (P + (encLR G b G.halt).length) % (14 * unit k) = ph k (!pos) + 3 * unit k := by
  have ha : unit k = 28 * (k + 1) := rfl
  rw [length_encLR]
  unfold adjust
  rw [if_pos rfl, show P + (7 * unit k + 2 * (3 * unit k / 2)) = P + 10 * unit k by omega]
  exact phase_halt hP

end Utmost.GeneraToGrill
