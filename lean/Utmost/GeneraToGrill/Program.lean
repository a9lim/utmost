import Utmost.GeneraTag
import Utmost.GeneraToGrill.Queue

/-!
# Genera Tag to Grill Tag: the program and the three encodings

The construction of <https://esolangs.org/wiki/Grill_Tag>, "Computational
class", as `universality/scripts/lab214/genera.py` has it. With `k` symbols
the unit of length is `a = 28 (k + 1)` (`unit k`). The program has `14 a`
runs, the first `7 a` for position 0 and the last `7 a` for position 1
(`half`), all 0 except a listed few at odd indices. A symbol is a block of
bits in one of three encodings, E, L and R.

One slip of the wiki's prose is corrected, as in the script: the second
variable grill of Encoding E has `a - 4` ones.

This file has the definitions and what the proof needs of the program:
`runAt_even` (a one read at an even pointer appends a single zero),
`runAt_live` (the run at an offset below `7 a` from a block that starts at a
multiple of `7 a` is `half` at that offset), `runAt_shift` (`3 a` late,
every run is 0), the listed runs (`half_R`, `half_L`, `half_E`), and the
arithmetic of block starts modulo `14 a` (`phase_add`).

Those three facts are all that the rest of the proof reads of the program,
and none of them is about its index 1. `Fit G rs` says that a program `rs`
has them; `Symbol.lean` and `GeneraToGrill.lean` are written for any program
that fits, `fit_runs` says that `runs G` does, and `Fit.of_agree` that so
does any program that differs from one that fits at index 1 only.
-/

namespace Utmost.GeneraToGrill

open GrillTag

variable {k : Nat}

/-- The unit of length `a` of the construction, for `k` symbols. -/
def unit (k : Nat) : Nat := 28 * (k + 1)

/-! ## The three encodings -/

/-- What the last grill of a symbol in Encoding L or R has over
    `3 a - 14 y - 10` ones: `7 a` for a symbol of even width, and `3 a / 2`
    for the halt symbol, whatever its width. -/
def adjust (G : Genera k) (y : Fin k) : Nat :=
  if y = G.halt then 3 * unit k / 2 else if G.odd y then 0 else 7 * unit k

/-- The number of ones of the last grill of a symbol in Encoding L or R. -/
def tail (G : Genera k) (y : Fin k) : Nat := 3 * unit k - 14 * y.val - 10 + adjust G y

/-- Encoding E of the symbol `y`, with `z` zeros at the end. -/
def core (k y z : Nat) : List Bool :=
  zeros (14 * y + 7) ++ grill (unit k - 3) ++ grill 7 ++ grill (unit k - 4) ++ zeros z

/-- Encoding E: `7 a` bits, or `14 a` for a symbol of even width. -/
def encE (G : Genera k) (y : Fin k) : List Bool :=
  core k y.val (3 * unit k - 14 * y.val - 10 + if G.odd y then 0 else 7 * unit k)

/-- Encoding L: `7 a` bits, or `21 a` for a symbol of even width, or `10 a`
    for the halt symbol. -/
def encL (G : Genera k) (y : Fin k) : List Bool :=
  zeros (unit k - 3) ++ grill (14 * y.val + 7) ++ grill 3 ++ grill (tail G y)

/-- Encoding R: as long as Encoding L. -/
def encR (G : Genera k) (y : Fin k) : List Bool :=
  zeros 1 ++ grill (14 * y.val + 7) ++ grill 3 ++ grill (tail G y) ++ zeros (unit k - 4)

/-- A word in Encoding E. -/
def word (G : Genera k) : List (Fin k) → List Bool
  | [] => []
  | y :: w => encE G y ++ word G w

/-- Encoding L, or Encoding R if `b`. -/
def encLR (G : Genera k) : Bool → Fin k → List Bool
  | false, y => encL G y
  | true, y => encR G y

/-- A word in Encodings L and R by turns: `b` says whether the first symbol
    is in Encoding R. -/
def wordLR (G : Genera k) : Bool → List (Fin k) → List Bool
  | _, [] => []
  | b, y :: w => encLR G b y ++ wordLR G (!b) w

/-! ## The program -/

/-- The three runs that give Encoding E's three grills, at the offsets 0, 2
    and 4 from the first. -/
def fixed (a r : Nat) : Nat :=
  if r = 0 then a - 3 else if r = 2 then 7 else if r = 4 then a - 4 else 0

/-- The seven runs that give an Encoding L and an Encoding R, at the offsets
    0, 2, …, 12 from the first; the one at 6 is 0. -/
def pair (G : Genera k) (yy : Fin k × Fin k) (r : Nat) : Nat :=
  if r = 0 then 14 * yy.1.val + 7 else if r = 2 then 3 else if r = 4 then tail G yy.1
  else if r = 8 then 14 * yy.2.val + 7 else if r = 10 then 3 else if r = 12 then tail G yy.2
  else 0

/-- The run at the offset `j` of the half of the program that serves the
    position `pos`:

    * `28 y + 17`, `+ 19`, `+ 21`: Encoding E from Encoding R;
    * `28 y + a + 13`, `+ 15`, `+ 17`: Encoding E from Encoding L;
    * `14 y + 2 a + 3`, …, `+ 15`: Encodings L and R of the production of
      `y` at `pos`, from Encoding E. -/
def half (G : Genera k) (pos : Bool) (j : Nat) : Nat :=
  if j < unit k then
    if 17 ≤ j ∧ (j - 17) / 28 < k then fixed (unit k) ((j - 17) % 28) else 0
  else if j < 2 * unit k then
    if unit k + 13 ≤ j ∧ (j - unit k - 13) / 28 < k then
      fixed (unit k) ((j - unit k - 13) % 28)
    else 0
  else if h : 2 * unit k + 3 ≤ j ∧ (j - 2 * unit k - 3) / 14 < k then
    pair G (G.prod ⟨(j - 2 * unit k - 3) / 14, h.2⟩ pos) ((j - 2 * unit k - 3) % 14)
  else 0

/-- The run at the index `i` of the program. -/
def run (G : Genera k) (i : Nat) : Nat :=
  if i < 7 * unit k then half G false i else half G true (i - 7 * unit k)

/-- The Grill Tag program of the Genera Tag system `G`: `14 a` runs. -/
def runs (G : Genera k) : List Nat := (List.range (14 * unit k)).map (run G)

theorem runs_length (G : Genera k) : (runs G).length = 14 * unit k := by
  simp [runs]

theorem runs_ne_nil (G : Genera k) : runs G ≠ [] := by
  intro h
  have hl := runs_length G
  rw [h] at hl
  have ha : unit k = 28 * (k + 1) := rfl
  simp at hl
  omega

theorem runAt_runs (G : Genera k) (p : Nat) :
    runAt (runs G) p = run G (p % (14 * unit k)) := by
  have ha : unit k = 28 * (k + 1) := rfl
  have h : p % (14 * unit k) < 14 * unit k := Nat.mod_lt _ (by omega)
  unfold runAt
  rw [runs_length]
  simp [runs, h]

/-! ## The listed runs -/

theorem half_R (G : Genera k) (pos : Bool) {y r j : Nat} (hy : y < k) (hr : r < 28)
    (hj : j = 28 * y + 17 + r) : half G pos j = fixed (unit k) r := by
  have ha : unit k = 28 * (k + 1) := rfl
  subst hj
  unfold half
  rw [if_pos (by omega), if_pos ⟨by omega, by omega⟩]
  congr 1
  omega

theorem half_L (G : Genera k) (pos : Bool) {y r j : Nat} (hy : y < k) (hr : r < 28)
    (hj : j = unit k + 28 * y + 13 + r) : half G pos j = fixed (unit k) r := by
  have ha : unit k = 28 * (k + 1) := rfl
  subst hj
  unfold half
  rw [if_neg (by omega), if_pos (by omega), if_pos ⟨by omega, by omega⟩]
  congr 1
  omega

theorem half_E (G : Genera k) (pos : Bool) (y : Fin k) {r j : Nat} (hr : r < 14)
    (hj : j = 2 * unit k + 14 * y.val + 3 + r) : half G pos j = pair G (G.prod y pos) r := by
  have ha : unit k = 28 * (k + 1) := rfl
  have hy := y.isLt
  subst hj
  unfold half
  rw [if_neg (by omega), if_neg (by omega), dif_pos (by constructor <;> omega)]
  have hy' : (⟨(2 * unit k + 14 * y.val + 3 + r - 2 * unit k - 3) / 14, by omega⟩ : Fin k) = y :=
    Fin.ext (by show (2 * unit k + 14 * y.val + 3 + r - 2 * unit k - 3) / 14 = y.val; omega)
  rw [hy']
  congr 1
  omega

/-- The runs at even offsets are 0. -/
theorem half_even (G : Genera k) (pos : Bool) {j : Nat} (hj : j % 2 = 0) : half G pos j = 0 := by
  have ha : unit k = 28 * (k + 1) := rfl
  unfold half
  split
  · split
    · unfold fixed
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · rfl
  · split
    · split
      · unfold fixed
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · rfl
    · split
      · unfold pair
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega)]
      · rfl

/-- The runs from the offset `3 a` on are 0. -/
theorem half_late (G : Genera k) (pos : Bool) {j : Nat} (hj : 3 * unit k ≤ j) :
    half G pos j = 0 := by
  have ha : unit k = 28 * (k + 1) := rfl
  unfold half
  rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega)]

/-! ## Pointers -/

/-- Where the half of the program for the position `pos` starts. -/
def ph (k : Nat) : Bool → Nat
  | false => 0
  | true => 7 * unit k

theorem ph_le (k : Nat) (pos : Bool) : ph k pos ≤ 7 * unit k := by
  cases pos
  · exact Nat.zero_le _
  · exact Nat.le_refl _

theorem run_ph (G : Genera k) (pos : Bool) {j : Nat} (hj : j < 7 * unit k) :
    run G (ph k pos + j) = half G pos j := by
  cases pos with
  | false =>
    show run G (0 + j) = _
    rw [Nat.zero_add]
    unfold run
    rw [if_pos hj]
  | true =>
    show run G (7 * unit k + j) = _
    unfold run
    rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-- The pointer `P + n`, modulo the length of the program. -/
theorem phase_step {P n φ φ' N : Nat} (hP : P % N = φ) (q : Nat) (h : φ + n = N * q + φ')
    (hφ' : φ' < N) : (P + n) % N = φ' := by
  rw [← Nat.mod_add_mod, hP, h, Nat.mul_add_mod, Nat.mod_eq_of_lt hφ']

/-- A block of `7 a` bits takes the pointer from one half of the program to
    the same place in the other. -/
theorem phase_add {P c : Nat} {pos : Bool} (hP : P % (14 * unit k) = ph k pos + c)
    (hc : c < 7 * unit k) : (P + 7 * unit k) % (14 * unit k) = ph k (!pos) + c := by
  cases pos with
  | false =>
    exact phase_step hP 0 (by show 0 + c + 7 * unit k = _ + (7 * unit k + c); omega)
      (by show 7 * unit k + c < _; omega)
  | true =>
    exact phase_step hP 1 (by show 7 * unit k + c + 7 * unit k = _ + (0 + c); omega)
      (by show 0 + c < _; omega)

/-- Two such blocks bring it back. -/
theorem phase_add2 {P c : Nat} {pos : Bool} (hP : P % (14 * unit k) = ph k pos + c)
    (hc : c < 7 * unit k) : (P + 14 * unit k) % (14 * unit k) = ph k pos + c := by
  have h := phase_add (phase_add hP hc) hc
  rw [Bool.not_not] at h
  rwa [show P + 14 * unit k = P + 7 * unit k + 7 * unit k by omega]

theorem phase_add3 {P c : Nat} {pos : Bool} (hP : P % (14 * unit k) = ph k pos + c)
    (hc : c < 7 * unit k) : (P + 21 * unit k) % (14 * unit k) = ph k (!pos) + c := by
  have h := phase_add (phase_add2 hP hc) hc
  rwa [show P + 21 * unit k = P + 14 * unit k + 7 * unit k by omega]

/-- The halt symbol's block of `10 a` bits leaves the pointer `3 a` late. -/
theorem phase_halt {P : Nat} {pos : Bool} (hP : P % (14 * unit k) = ph k pos) :
    (P + 10 * unit k) % (14 * unit k) = ph k (!pos) + 3 * unit k := by
  have ha : unit k = 28 * (k + 1) := rfl
  have h3 : (P + 3 * unit k) % (14 * unit k) = ph k pos + 3 * unit k := by
    cases pos with
    | false => exact phase_step hP 0 (by show 0 + _ = _ + (0 + _); omega) (by show 0 + _ < _; omega)
    | true =>
      exact phase_step hP 0 (by show 7 * unit k + _ = _ + (7 * unit k + _); omega)
        (by show 7 * unit k + _ < _; omega)
  have h := phase_add h3 (by omega)
  rwa [show P + 10 * unit k = P + 3 * unit k + 7 * unit k by omega]

/-- A pointer that is `c` past the start of a half, for an even `c`, is
    even. -/
theorem even_of_phase {P c : Nat} {pos : Bool} (hP : P % (14 * unit k) = ph k pos + c)
    (hc : c % 2 = 0) : P % 2 = 0 := by
  have ha : unit k = 28 * (k + 1) := rfl
  have h2 : 2 ∣ 14 * unit k := ⟨7 * unit k, by omega⟩
  rw [← Nat.mod_mod_of_dvd P h2, hP]
  cases pos with
  | false => show (0 + c) % 2 = 0; omega
  | true => show (7 * unit k + c) % 2 = 0; omega

/-- A one read at an even pointer appends a single zero. -/
theorem runAt_even (G : Genera k) {p : Nat} (hp : p % 2 = 0) : runAt (runs G) p = 0 := by
  have ha : unit k = 28 * (k + 1) := rfl
  have h2 : 2 ∣ 14 * unit k := ⟨7 * unit k, by omega⟩
  have hm : p % (14 * unit k) % 2 = 0 := by rw [Nat.mod_mod_of_dvd p h2]; exact hp
  rw [runAt_runs]
  unfold run
  split
  · exact half_even G false hm
  · exact half_even G true (by omega)

/-- The run at the offset `j` from a block that starts where a half of the
    program does. -/
theorem runAt_live (G : Genera k) {P : Nat} {pos : Bool} (hP : P % (14 * unit k) = ph k pos)
    {j : Nat} (hj : j < 7 * unit k) : runAt (runs G) (P + j) = half G pos j := by
  have hph := ph_le k pos
  rw [runAt_runs, phase_step hP 0 (Nat.zero_add _).symm (by omega), run_ph G pos hj]

/-- `3 a` late, every run within `4 a` of the start of a block is 0. -/
theorem runAt_shift (G : Genera k) {P : Nat} {pos : Bool}
    (hP : P % (14 * unit k) = ph k pos + 3 * unit k) {j : Nat} (hj : j < 4 * unit k) :
    runAt (runs G) (P + j) = 0 := by
  have hph := ph_le k pos
  rw [runAt_runs, phase_step hP 0 (show ph k pos + 3 * unit k + j = _ + (ph k pos + (3 * unit k + j))
    by omega) (by omega), run_ph G pos (by omega)]
  exact half_late G pos (by omega)

/-! ## What the proof reads of the program -/

/-- The program `rs` has the runs that the simulation of `G` reads. The three
    fields are all that `Symbol.lean` and `GeneraToGrill.lean` use of a
    program, and they leave its index 1 free: that index is odd, it is below
    the offset 2 where `live` starts, and it is not `3 a` late. -/
structure Fit (G : Genera k) (rs : List Nat) : Prop where
  /-- A one read at an even pointer appends a single zero. -/
  even : ∀ {p : Nat}, p % 2 = 0 → runAt rs p = 0
  /-- The run at the offset `j`, from 2 on, from a block that starts where a
      half of the program does. -/
  live : ∀ {P : Nat} {pos : Bool}, P % (14 * unit k) = ph k pos → ∀ {j : Nat}, 2 ≤ j →
    j < 7 * unit k → runAt rs (P + j) = half G pos j
  /-- `3 a` late, every run within `4 a` of the start of a block is 0. -/
  shift : ∀ {P : Nat} {pos : Bool}, P % (14 * unit k) = ph k pos + 3 * unit k →
    ∀ {j : Nat}, j < 4 * unit k → runAt rs (P + j) = 0

theorem fit_runs (G : Genera k) : Fit G (runs G) :=
  ⟨runAt_even G, fun hP _ _ hj => runAt_live G hP hj, runAt_shift G⟩

/-- None of the pointers at which `Fit` reads a run is at index 1 of the
    program, so a program that agrees with a fitting one everywhere else
    fits. -/
theorem Fit.of_agree {G : Genera k} {rs rs' : List Nat} (h : Fit G rs)
    (hag : ∀ q, q % (14 * unit k) ≠ 1 → runAt rs' q = runAt rs q) : Fit G rs' where
  even {p} hp := by
    have ha : unit k = 28 * (k + 1) := rfl
    have h2 : 2 ∣ 14 * unit k := ⟨7 * unit k, by omega⟩
    have hm : p % (14 * unit k) % 2 = p % 2 := Nat.mod_mod_of_dvd p h2
    rw [hag p (by omega)]
    exact h.even hp
  live {P pos} hP {j} h2 hj := by
    have hph := ph_le k pos
    have hm : (P + j) % (14 * unit k) = ph k pos + j :=
      phase_step hP 0 (Nat.zero_add _).symm (by omega)
    rw [hag _ (by omega)]
    exact h.live hP h2 hj
  shift {P pos} hP {j} hj := by
    have ha : unit k = 28 * (k + 1) := rfl
    have hph := ph_le k pos
    have hm : (P + j) % (14 * unit k) = ph k pos + 3 * unit k + j :=
      phase_step hP 0 (Nat.zero_add _).symm (by omega)
    rw [hag _ (by omega)]
    exact h.shift hP hj

end Utmost.GeneraToGrill
