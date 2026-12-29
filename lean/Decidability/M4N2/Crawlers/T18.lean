import Utmost.SpanBound
import Utmost.Cell

/-!
# `1LA0LB_0LC---_0RD0RA_1RC0RC`: the crawler T18, by a bound on its halting runs

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 3,745,623,777), T18 of
`decidability/targets/4x2-t18.md`. `A`: 0 → 1LA, 1 → 0LB. `B`: 0 → 0LC, 1 halts.
`C`: 0 → 0RD, 1 → 0RA. `D`: 0 → 1RC, 1 → 0RC.

Its non-halting runs grow without bound, and a `Span` certificate for it would need side
automata far too large (§11 of the notes), so the proof bounds the tape of *halting* runs
instead: every configuration of a halting run stores at most three cells more than the start
(`halting_good`), and `Utmost/SpanBound.lean` turns such a bound into a decider.

**Canonical configurations.** `Can S (runs as)` is `C` on a 0, with `1 0 S` to its left and the
runs `1^{a₁} 0 … 0 1^{aₙ}` to its right. From one, `C` sweeps right over the runs, three 1s at
a time, passing runs of length `≡ 1`, and turns at the first run of length `≡ 2` (`T2`) or of
length `≡ 0` (`T0`, `T0′`, by what follows it) (`cpass_spec`). `A` then sweeps left over the
blocks the right pass left behind, writing tokens onto the runs (`apass`, `psi`, `trun`) until
it turns into the next canonical configuration on a `1 0 0`, halts on a `1 1`, or runs off the
left end (`apass_turn`, `apass_halt`, `apass_esc`). Everything that does not halt here runs off
to one side for ever: a blank left half (but `B` on a 1), or `C` on a 0 or `D` with a blank
right half, is in the closed set `N`.

**The potential.** A round grows the tape only when the right pass reaches the end of the tape,
in `T2` on a last run of 2 or in `T0′` on a last run of 1, by one cell each time. The left pass
adds an even number of 1s to the first run it writes on (`BL_lead`), so the last run keeps its
parity, and `pot` (2 for an odd last run, 1 for a last run of 2, 0 otherwise) bounds the growth
still to come: `lenC + pot` never rises (`round`). The pair `3 0` that `T0` leaves in front of a
run of 2 is allowed by the invariant `Inv`; `[3, 2]`, `[3, 0]` and `[4]` never halt.

**The first growth.** Before a halting run first grows its tape no configuration stores more
cells than the start; the first growth is `C` on a 1 at the right end, and three steps later
`A` starts a left pass in front of `1 1`, which turns into a canonical configuration with
`pot ≤ 2` (`grow_good`).
-/

namespace Decidability.M4N2.Crawlers.T18

open Utmost

/-- Standard-format TM (4, 2): `1LA0LB_0LC---_0RD0RA_1RC0RC` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .halt
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | _, _ => .halt

abbrev Sym := Fin 2

/-- The head of a half-tape, blank beyond its end. -/
def hd0 (l : List Sym) : Sym := l.headD 0

theorem sym_cases (x : Sym) : x = 0 ∨ x = 1 := by
  revert x; decide

theorem state_cases (q : Fin 4) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
  revert q; decide

/-! ## Steps -/

theorem step_A0 (l r : List Sym) :
    step machine (.running 0 ⟨l, 0, r⟩) = .running 0 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem step_A1 (l r : List Sym) :
    step machine (.running 0 ⟨l, 1, r⟩) = .running 1 ⟨l.tail, hd0 l, 0 :: r⟩ := by
  cases l <;> rfl

theorem step_B0 (l r : List Sym) :
    step machine (.running 1 ⟨l, 0, r⟩) = .running 2 ⟨l.tail, hd0 l, 0 :: r⟩ := by
  cases l <;> rfl

theorem step_B1 (l r : List Sym) :
    step machine (.running 1 ⟨l, 1, r⟩) = .halted ⟨l, 1, r⟩ := rfl

theorem step_C0 (l r : List Sym) :
    step machine (.running 2 ⟨l, 0, r⟩) = .running 3 ⟨0 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_C1 (l r : List Sym) :
    step machine (.running 2 ⟨l, 1, r⟩) = .running 0 ⟨0 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_D0 (l r : List Sym) :
    step machine (.running 3 ⟨l, 0, r⟩) = .running 2 ⟨1 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_D1 (l r : List Sym) :
    step machine (.running 3 ⟨l, 1, r⟩) = .running 2 ⟨0 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

/-! ## Bounded stretches of a run

`len t` is the number of cells the two lists of `t` store. A step keeps it, except a step right
off the end of the right list or left off the end of the left list, which adds one. -/

def len (t : Tape 2) : Nat := t.left.length + t.right.length

/-- Every running configuration of the run from `c` stores at most `E` cells. -/
def Good (E : Nat) (c : Config 4 2) : Prop :=
  ∀ (i : Nat) (q : Fin 4) (t : Tape 2), run machine i c = .running q t → len t ≤ E

/-- `c` reaches `c'` in at least one step, every configuration before `c'` running and storing
    at most `E` cells. -/
def Reach (E : Nat) (c c' : Config 4 2) : Prop :=
  ∃ j, 1 ≤ j ∧ run machine j c = c' ∧
    ∀ i, i < j → ∃ (q : Fin 4) (t : Tape 2), run machine i c = .running q t ∧ len t ≤ E

theorem run_succ' (i : Nat) (c : Config 4 2) : run machine (i + 1) c = step machine (run machine i c) := by
  rw [run_add]; rfl

theorem reach_one {E : Nat} {q q' : Fin 4} {t t' : Tape 2}
    (h : step machine (.running q t) = .running q' t') (hl : len t ≤ E) :
    Reach E (.running q t) (.running q' t') := by
  refine ⟨1, Nat.le_refl _, h, fun i hi => ?_⟩
  have : i = 0 := by omega
  subst this
  exact ⟨q, t, rfl, hl⟩

theorem reach_halt {E : Nat} {q : Fin 4} {t t' : Tape 2}
    (h : step machine (.running q t) = .halted t') (hl : len t ≤ E) :
    Reach E (.running q t) (.halted t') := by
  refine ⟨1, Nat.le_refl _, h, fun i hi => ?_⟩
  have : i = 0 := by omega
  subst this
  exact ⟨q, t, rfl, hl⟩

theorem Reach.trans {E : Nat} {c c' c'' : Config 4 2} (h1 : Reach E c c') (h2 : Reach E c' c'') :
    Reach E c c'' := by
  obtain ⟨j1, hj1, e1, b1⟩ := h1
  obtain ⟨j2, _, e2, b2⟩ := h2
  refine ⟨j1 + j2, by omega, ?_, fun i hi => ?_⟩
  · rw [run_add, e1, e2]
  · by_cases hij : i < j1
    · exact b1 i hij
    · obtain ⟨q, t, e, hl⟩ := b2 (i - j1) (by omega)
      refine ⟨q, t, ?_, hl⟩
      have : i = j1 + (i - j1) := by omega
      rw [this, run_add, e1, e]

theorem Reach.mono {E E' : Nat} {c c' : Config 4 2} (h : Reach E c c') (hE : E ≤ E') :
    Reach E' c c' := by
  obtain ⟨j, hj, e, b⟩ := h
  refine ⟨j, hj, e, fun i hi => ?_⟩
  obtain ⟨q, t, e', hl⟩ := b i hi
  exact ⟨q, t, e', Nat.le_trans hl hE⟩

theorem good_of_reach {E : Nat} {c c' : Config 4 2} (h : Reach E c c') (hg : Good E c') :
    Good E c := by
  obtain ⟨j, _, e, b⟩ := h
  intro i q t hi
  by_cases hij : i < j
  · obtain ⟨q', t', e', hl⟩ := b i hij
    rw [hi] at e'
    cases e'
    exact hl
  · have : i = j + (i - j) := by omega
    rw [this, run_add, e] at hi
    exact hg _ _ _ hi

theorem good_halted (E : Nat) (t : Tape 2) : Good E (.halted t) := by
  intro i q t' h
  rw [run_halted] at h
  cases h

theorem good_of_reach_halted {E : Nat} {c : Config 4 2} {t : Tape 2} (h : Reach E c (.halted t)) :
    Good E c :=
  good_of_reach h (good_halted E t)

/-- A run that reaches a configuration that never halts never halts. -/
theorem not_halts_of_reach {E : Nat} {c c' : Config 4 2} (h : Reach E c c') (hc' : ¬ Halts machine c') :
    ¬ Halts machine c := by
  obtain ⟨j, _, e, _⟩ := h
  intro hh
  exact hc' (e ▸ Span.halts_run machine j c hh)

/-- A run that halts at time `k` and reaches `c'` halts from `c'` at an earlier time. -/
theorem halt_after {E k : Nat} {c c' : Config 4 2} (h : Reach E c c')
    (hk : (run machine k c).isHalted = true) :
    ∃ k', k' < k ∧ (run machine k' c').isHalted = true := by
  obtain ⟨j, hj, e, b⟩ := h
  by_cases hkj : k < j
  · obtain ⟨q, t, e', _⟩ := b k hkj
    rw [e'] at hk
    exact absurd hk Bool.false_ne_true
  · refine ⟨k - j, by omega, ?_⟩
    have : k = j + (k - j) := by omega
    rw [this, run_add, e] at hk
    exact hk

/-! ## Configurations that never halt

The closed set of `decidability/targets/4x2-crawlers2.md` §2 (`crawlers2/T18.zl`), as `utmost
closed --search` finds it: the left automaton reads the left half from its far end and stays in
state `0` while it has read no `1 1` and its last symbol is `0` (the blank half-tape among them),
the right automaton has six states. Its classes include every configuration with a blank left
half (but `B` on a `1`, which halts), and `C` on a `0` and `D` on anything with a blank right
half: these run off to one side for ever. -/

def N : Mitm :=
  Mitm.ofTables 4 2 3 6
    [0, 1, 0, 2, 2, 2]
    [0, 1, 2, 3, 4, 1, 5, 3, 2, 3, 5, 3]
    0x145013000000fc5fff03f03fffffff03ffff

theorem N_check : N.check machine = true := by decide +kernel

theorem not_halts_of_N {q : Fin 4} {t : Tape 2} (h : N.inN q t = true) :
    ¬ Halts machine (.running q t) :=
  N.not_halts_of_check machine N_check q t h

theorem classL_lt (l : List Sym) : N.classL l < 3 :=
  Mitm.classL_lt N (by decide) (fun a ha x => by
    have hx := x.isLt
    have ha' : a < 3 := ha
    have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases this with rfl | rfl | rfl <;> (have : x.val = 0 ∨ x.val = 1 := by omega) <;>
      rcases this with h | h <;> simp [N, Mitm.ofTables, h]) l

theorem classR_lt (r : List Sym) : N.classR r < 6 :=
  Mitm.classR_lt N (by decide) (fun b hb x => by
    have hx := x.isLt
    have hb' : b < 6 := hb
    have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (have : x.val = 0 ∨ x.val = 1 := by omega) <;>
      rcases this with h | h <;> simp [N, Mitm.ofTables, h]) r

theorem N_blank_left_tab : ∀ q : Fin 4, ∀ s : Fin 2, ∀ b : Fin 6, ¬ (q.val = 1 ∧ s.val = 1) →
    N.nonhalt 0 q.val s.val b.val = true := by decide

theorem N_C0_tab : ∀ a : Fin 3, N.nonhalt a.val 2 0 0 = true := by decide

theorem N_D_tab : ∀ a : Fin 3, ∀ s : Fin 2, N.nonhalt a.val 3 s.val 0 = true := by decide

/-- A blank left half never halts, but for `B` on a `1`. -/
theorem nh_left {q : Fin 4} {h : Sym} (r : List Sym) (hq : ¬ (q.val = 1 ∧ h.val = 1)) :
    ¬ Halts machine (.running q ⟨[], h, r⟩) :=
  not_halts_of_N (N_blank_left_tab q h ⟨_, classR_lt r⟩ hq)

/-- `C` on a `0` with a blank right half runs off to the right. -/
theorem nh_C0 (l : List Sym) : ¬ Halts machine (.running 2 ⟨l, 0, []⟩) :=
  not_halts_of_N (N_C0_tab ⟨_, classL_lt l⟩)

/-- `D` with a blank right half runs off to the right. -/
theorem nh_D (l : List Sym) (h : Sym) : ¬ Halts machine (.running 3 ⟨l, h, []⟩) :=
  not_halts_of_N (N_D_tab ⟨_, classL_lt l⟩ h)

/-! ## Macro steps

`Z L r`: `C` on a `0`, `L` to its left and `r` to its right (lists nearest first). `Al l R`: `A`
on the first cell of `l`, the rest of `l` to its left and `R` to its right. `Can S r`: a
*canonical* configuration, `Z (1 :: 0 :: S) r`, as the turn `A4` leaves it. -/

def Z (L r : List Sym) : Config 4 2 := .running 2 ⟨L, 0, r⟩
def Al (l R : List Sym) : Config 4 2 := .running 0 ⟨l.tail, hd0 l, R⟩
def Can (S r : List Sym) : Config 4 2 := Z (1 :: 0 :: S) r

/-- The length bookkeeping of a macro step. -/
macro "lenb" : tactic =>
  `(tactic| (simp only [len, Al, Z, Can, hd0, List.tail_cons, List.tail_nil, List.length_cons, List.length_nil,
    List.length_append] at *; omega))

/-- `C` passes three 1s: `1 1 1 → 0 1 0`, and stands on the third. -/
theorem m_tok {E : Nat} (L r : List Sym) (hE : L.length + r.length + 3 ≤ E) :
    Reach E (Z L (1 :: 1 :: 1 :: r)) (Z (1 :: 0 :: 0 :: L) r) :=
  (reach_one (q' := 3) (t' := ⟨0 :: L, 1, 1 :: 1 :: r⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 2) (t' := ⟨0 :: 0 :: L, 1, 1 :: r⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 0) (t' := ⟨0 :: 0 :: 0 :: L, 1, r⟩) (by cases r <;> rfl) (by lenb)).trans <|
  (reach_one (q' := 1) (t' := ⟨0 :: 0 :: L, 0, 0 :: r⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 2) (t' := ⟨0 :: L, 0, 0 :: 0 :: r⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 3) (t' := ⟨0 :: 0 :: L, 0, 0 :: r⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 2) (t' := ⟨1 :: 0 :: 0 :: L, 0, r⟩) (by cases r <;> rfl) (by lenb))

/-- `C` passes a single 1 and the 0 after it. -/
theorem m_one {E : Nat} (L r : List Sym) (hE : L.length + r.length + 2 ≤ E) :
    Reach E (Z L (1 :: 0 :: r)) (Z (0 :: 0 :: L) r) :=
  (reach_one (q' := 3) (t' := ⟨0 :: L, 1, 0 :: r⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 2) (t' := ⟨0 :: 0 :: L, 0, r⟩) (by cases r <;> rfl) (by lenb))

/-- `C` passes two 0s, writing `0 1`. -/
theorem m_zz {E : Nat} (L r : List Sym) (hE : L.length + r.length + 2 ≤ E) :
    Reach E (Z L (0 :: 0 :: r)) (Z (1 :: 0 :: L) r) :=
  (reach_one (q' := 3) (t' := ⟨0 :: L, 0, 0 :: r⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 2) (t' := ⟨1 :: 0 :: L, 0, r⟩) (by cases r <;> rfl) (by lenb))

/-- `T2`: `C` on `0 1 1 0`, the last 1 of a run of length `≡ 2` before a 0. -/
theorem m_t2 {E : Nat} (L r : List Sym) (hE : L.length + r.length + 3 ≤ E) :
    Reach E (Z L (1 :: 1 :: 0 :: r)) (Al (0 :: 0 :: L) (1 :: 1 :: r)) :=
  (reach_one (q' := 3) (t' := ⟨0 :: L, 1, 1 :: 0 :: r⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 2) (t' := ⟨0 :: 0 :: L, 1, 0 :: r⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 0) (t' := ⟨0 :: 0 :: 0 :: L, 0, r⟩) (by cases r <;> rfl) (by lenb)).trans <|
  (reach_one (q' := 0) (t' := ⟨0 :: 0 :: L, 0, 1 :: r⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 0) (t' := ⟨0 :: L, 0, 1 :: 1 :: r⟩) rfl (by lenb))

/-- `T2` on the last run: the tape grows by one cell. -/
theorem m_t2e {E : Nat} (L : List Sym) (hE : L.length + 3 ≤ E) :
    Reach E (Z L [1, 1]) (Al (0 :: 0 :: L) [1, 1]) :=
  (reach_one (q' := 3) (t' := ⟨0 :: L, 1, [1]⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 2) (t' := ⟨0 :: 0 :: L, 1, []⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 0) (t' := ⟨0 :: 0 :: 0 :: L, 0, []⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 0) (t' := ⟨0 :: 0 :: L, 0, [1]⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 0) (t' := ⟨0 :: L, 0, [1, 1]⟩) rfl (by lenb))

/-- `T0`: `C` on a 0 before `0 1 1`, after a run of length `≡ 0`. -/
theorem m_t0 {E : Nat} (L r : List Sym) (hE : L.length + r.length + 3 ≤ E) :
    Reach E (Z L (0 :: 1 :: 1 :: r)) (Al (0 :: L) (1 :: 1 :: 0 :: r)) :=
  (reach_one (q' := 3) (t' := ⟨0 :: L, 0, 1 :: 1 :: r⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 2) (t' := ⟨1 :: 0 :: L, 1, 1 :: r⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 0) (t' := ⟨0 :: 1 :: 0 :: L, 1, r⟩) (by cases r <;> rfl) (by lenb)).trans <|
  (reach_one (q' := 1) (t' := ⟨1 :: 0 :: L, 0, 0 :: r⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 2) (t' := ⟨0 :: L, 1, 0 :: 0 :: r⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 0) (t' := ⟨0 :: 0 :: L, 0, 0 :: r⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 0) (t' := ⟨0 :: L, 0, 1 :: 0 :: r⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 0) (t' := ⟨L, 0, 1 :: 1 :: 0 :: r⟩) rfl (by lenb))

/-- `T0′`: `C` on a 0 before `0 1 0`, after a run of length `≡ 0`. -/
theorem m_t0' {E : Nat} (L r : List Sym) (hE : L.length + r.length + 3 ≤ E) :
    Reach E (Z L (0 :: 1 :: 0 :: r)) (Al (1 :: 0 :: L) (1 :: 1 :: r)) :=
  (reach_one (q' := 3) (t' := ⟨0 :: L, 0, 1 :: 0 :: r⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 2) (t' := ⟨1 :: 0 :: L, 1, 0 :: r⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 0) (t' := ⟨0 :: 1 :: 0 :: L, 0, r⟩) (by cases r <;> rfl) (by lenb)).trans <|
  (reach_one (q' := 0) (t' := ⟨1 :: 0 :: L, 0, 1 :: r⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 0) (t' := ⟨0 :: L, 1, 1 :: 1 :: r⟩) rfl (by lenb))

/-- `T0′` before the last cell: the tape grows by one cell. -/
theorem m_t0'e {E : Nat} (L : List Sym) (hE : L.length + 3 ≤ E) :
    Reach E (Z L [0, 1]) (Al (1 :: 0 :: L) [1, 1]) :=
  (reach_one (q' := 3) (t' := ⟨0 :: L, 0, [1]⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 2) (t' := ⟨1 :: 0 :: L, 1, []⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 0) (t' := ⟨0 :: 1 :: 0 :: L, 0, []⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 0) (t' := ⟨1 :: 0 :: L, 0, [1]⟩) rfl (by lenb)).trans <|
  (reach_one (q' := 0) (t' := ⟨0 :: L, 1, [1, 1]⟩) rfl (by lenb))

/-- `C` on a 0 with a single 1 after it and nothing beyond runs off to the right. -/
theorem nh_one_end (L : List Sym) : ¬ Halts machine (Z L [1]) :=
  not_halts_of_reach (E := L.length + 2)
    ((reach_one (q' := 3) (t' := ⟨0 :: L, 1, []⟩) rfl (by lenb)).trans
      (reach_one (q' := 2) (t' := ⟨0 :: 0 :: L, 0, []⟩) rfl (by lenb)))
    (nh_C0 _)

/-- `C` on a 0 with a single 0 after it and nothing beyond runs off to the right. -/
theorem nh_zero_end (L : List Sym) : ¬ Halts machine (Z L [0]) :=
  not_halts_of_reach (E := L.length + 2)
    (reach_one (q' := 3) (t' := ⟨0 :: L, 0, []⟩) rfl (by lenb))
    (nh_D _ _)

/-! ## The left pass

`A` moving left reads the cells nearest first: a `0` becomes `1` (`A1`, token `false`); `1 1`
halts (`A2`); `1 0 1` becomes `1 1 0` and goes on three cells further (`A3`, token `true`);
`1 0 0` becomes `0 1 0` and turns into `C` on its last cell (`A4`), a canonical configuration.
`apass l` is the outcome from `A` on the first cell of `l`, with the tokens in the order they
are written; `psi ts R` is the right half they leave, the first token nearest `R`. -/

inductive AEnd
  | halt
  | esc
  | turn (S : List Sym) (ts : List Bool)

def AEnd.cons (b : Bool) : AEnd → AEnd
  | .turn S ts => .turn S (b :: ts)
  | e => e

def apass : List Sym → AEnd
  | [] => .esc
  | x :: l =>
    if x = 0 then (apass l).cons false
    else match l with
      | [] => .esc
      | y :: l' =>
        if y = 1 then .halt
        else match l' with
          | [] => .esc
          | z :: l'' => if z = 1 then (apass l'').cons true else .turn l'' []

def psi : List Bool → List Sym → List Sym
  | [], R => R
  | false :: ts, R => psi ts (1 :: R)
  | true :: ts, R => psi ts (1 :: 1 :: 0 :: R)

theorem cons_esc {b : Bool} {e : AEnd} (h : e.cons b = .esc) : e = .esc := by
  cases e <;> first | rfl | cases h

theorem cons_halt {b : Bool} {e : AEnd} (h : e.cons b = .halt) : e = .halt := by
  cases e <;> first | rfl | cases h

theorem cons_turn {b : Bool} {e : AEnd} {S : List Sym} {ts : List Bool}
    (h : e.cons b = .turn S ts) : ∃ ts', ts = b :: ts' ∧ e = .turn S ts' := by
  cases e with
  | turn S' ts' =>
    simp only [AEnd.cons, AEnd.turn.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ts', rfl, rfl⟩
  | _ => cases h

theorem apass_zero (l : List Sym) : apass (0 :: l) = (apass l).cons false := by
  rw [apass.eq_def]; simp

theorem apass_one_nil : apass [1] = .esc := by rw [apass.eq_def]; simp

theorem apass_one_one (l : List Sym) : apass (1 :: 1 :: l) = .halt := by rw [apass.eq_def]; simp

theorem apass_one_zero_nil : apass [1, 0] = .esc := by rw [apass.eq_def]; simp

theorem apass_a3 (l : List Sym) : apass (1 :: 0 :: 1 :: l) = (apass l).cons true := by
  rw [apass.eq_def]; simp

theorem apass_a4 (l : List Sym) : apass (1 :: 0 :: 0 :: l) = .turn l [] := by rw [apass.eq_def]; simp

/-- The left pass escapes: the run never halts. -/
theorem apass_esc : ∀ (l R : List Sym), apass l = .esc → ¬ Halts machine (Al l R)
  | [], R, _ => nh_left R (by decide)
  | x :: l, R, h => by
    rcases sym_cases x with rfl | rfl
    · rw [apass_zero] at h
      have ih := apass_esc l (1 :: R) (cons_esc h)
      refine not_halts_of_reach (E := l.length + R.length + 1) ?_ ih
      cases l with
      | nil => exact reach_one (q' := 0) (t' := ⟨[], 0, 1 :: R⟩) rfl (by lenb)
      | cons y l => exact reach_one (q' := 0) (t' := ⟨l, y, 1 :: R⟩) rfl (by lenb)
    · cases l with
      | nil => exact nh_left R (by decide)
      | cons y l =>
        rcases sym_cases y with rfl | rfl
        · cases l with
          | nil =>
            exact not_halts_of_reach (E := 2 + R.length)
              (reach_one (q' := 1) (t' := ⟨[], 0, 0 :: R⟩) rfl (by lenb)) (nh_left _ (by decide))
          | cons z l =>
            rcases sym_cases z with rfl | rfl
            · rw [apass_a4] at h; cases h
            · rw [apass_a3] at h
              have h' := cons_esc h
              cases l with
              | nil =>
                exact not_halts_of_reach (E := 3 + R.length)
                  ((reach_one (q' := 1) (t' := ⟨[1], 0, 0 :: R⟩) rfl (by lenb)).trans
                    (reach_one (q' := 2) (t' := ⟨[], 1, 0 :: 0 :: R⟩) rfl (by lenb)))
                  (nh_left _ (by decide))
              | cons w l =>
                have ih := apass_esc (w :: l) (1 :: 1 :: 0 :: R) h'
                refine not_halts_of_reach (E := l.length + R.length + 4) ?_ ih
                exact
                  (reach_one (q' := 1) (t' := ⟨1 :: w :: l, 0, 0 :: R⟩) rfl (by lenb)).trans <|
                  (reach_one (q' := 2) (t' := ⟨w :: l, 1, 0 :: 0 :: R⟩) rfl (by lenb)).trans <|
                  (reach_one (q' := 0) (t' := ⟨0 :: w :: l, 0, 0 :: R⟩) rfl (by lenb)).trans <|
                  (reach_one (q' := 0) (t' := ⟨w :: l, 0, 1 :: 0 :: R⟩) rfl (by lenb)).trans <|
                  (reach_one (q' := 0) (t' := ⟨l, w, 1 :: 1 :: 0 :: R⟩) rfl (by lenb))
        · rw [apass_one_one] at h; cases h

/-- The left pass halts. -/
theorem apass_halt {E : Nat} : ∀ (l R : List Sym), l.length + R.length ≤ E + 1 → apass l = .halt →
    ∃ t, Reach E (Al l R) (.halted t)
  | [], _, _, h => by cases h
  | x :: l, R, hE, h => by
    rcases sym_cases x with rfl | rfl
    · rw [apass_zero] at h
      have h' := cons_halt h
      cases l with
      | nil => cases h'
      | cons y l =>
        obtain ⟨t, ht⟩ := apass_halt (E := E) (y :: l) (1 :: R) (by lenb) h'
        exact ⟨t, (reach_one (q' := 0) (t' := ⟨l, y, 1 :: R⟩) rfl (by lenb)).trans ht⟩
    · cases l with
      | nil => cases h
      | cons y l =>
        rcases sym_cases y with rfl | rfl
        · cases l with
          | nil => cases h
          | cons z l =>
            rcases sym_cases z with rfl | rfl
            · rw [apass_a4] at h; cases h
            · rw [apass_a3] at h
              have h' := cons_halt h
              cases l with
              | nil => cases h'
              | cons w l =>
                obtain ⟨t, ht⟩ := apass_halt (E := E) (w :: l) (1 :: 1 :: 0 :: R) (by lenb) h'
                refine ⟨t, ?_⟩
                exact
                  (reach_one (q' := 1) (t' := ⟨1 :: w :: l, 0, 0 :: R⟩) rfl (by lenb)).trans <|
                  (reach_one (q' := 2) (t' := ⟨w :: l, 1, 0 :: 0 :: R⟩) rfl (by lenb)).trans <|
                  (reach_one (q' := 0) (t' := ⟨0 :: w :: l, 0, 0 :: R⟩) rfl (by lenb)).trans <|
                  (reach_one (q' := 0) (t' := ⟨w :: l, 0, 1 :: 0 :: R⟩) rfl (by lenb)).trans <|
                  (reach_one (q' := 0) (t' := ⟨l, w, 1 :: 1 :: 0 :: R⟩) rfl (by lenb)).trans ht
        · exact ⟨⟨l, 1, 0 :: R⟩,
            (reach_one (q' := 1) (t' := ⟨l, 1, 0 :: R⟩) rfl (by lenb)).trans
              (reach_halt rfl (by lenb))⟩

/-- The left pass turns: it reaches a canonical configuration, storing as many cells. -/
theorem apass_turn {E : Nat} : ∀ (l R : List Sym) (S : List Sym) (ts : List Bool),
    l.length + R.length ≤ E + 1 → apass l = .turn S ts →
    Reach E (Al l R) (Can S (psi ts R)) ∧ S.length + 3 + (psi ts R).length = l.length + R.length
  | [], _, _, _, _, h => by cases h
  | x :: l, R, S, ts, hE, h => by
    rcases sym_cases x with rfl | rfl
    · rw [apass_zero] at h
      obtain ⟨ts', rfl, h'⟩ := cons_turn h
      cases l with
      | nil => cases h'
      | cons y l =>
        obtain ⟨hr, hl⟩ := apass_turn (E := E) (y :: l) (1 :: R) S ts' (by lenb) h'
        refine ⟨(reach_one (q' := 0) (t' := ⟨l, y, 1 :: R⟩) rfl (by lenb)).trans hr, ?_⟩
        show S.length + 3 + (psi ts' (1 :: R)).length = _
        rw [hl]; simp only [List.length_cons]; omega
    · cases l with
      | nil => cases h
      | cons y l =>
        rcases sym_cases y with rfl | rfl
        · cases l with
          | nil => cases h
          | cons z l =>
            rcases sym_cases z with rfl | rfl
            · rw [apass_a4] at h
              simp only [AEnd.turn.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨?_, by simp only [psi, List.length_cons] <;> omega⟩
              exact
                (reach_one (q' := 1) (t' := ⟨0 :: l, 0, 0 :: R⟩) rfl (by lenb)).trans <|
                (reach_one (q' := 2) (t' := ⟨l, 0, 0 :: 0 :: R⟩) rfl (by lenb)).trans <|
                (reach_one (q' := 3) (t' := ⟨0 :: l, 0, 0 :: R⟩) rfl (by lenb)).trans <|
                (reach_one (q' := 2) (t' := ⟨1 :: 0 :: l, 0, R⟩) rfl (by lenb))
            · rw [apass_a3] at h
              obtain ⟨ts', rfl, h'⟩ := cons_turn h
              cases l with
              | nil => cases h'
              | cons w l =>
                obtain ⟨hr, hl⟩ := apass_turn (E := E) (w :: l) (1 :: 1 :: 0 :: R) S ts' (by lenb) h'
                refine ⟨?_, ?_⟩
                · exact
                    (reach_one (q' := 1) (t' := ⟨1 :: w :: l, 0, 0 :: R⟩) rfl (by lenb)).trans <|
                    (reach_one (q' := 2) (t' := ⟨w :: l, 1, 0 :: 0 :: R⟩) rfl (by lenb)).trans <|
                    (reach_one (q' := 0) (t' := ⟨0 :: w :: l, 0, 0 :: R⟩) rfl (by lenb)).trans <|
                    (reach_one (q' := 0) (t' := ⟨w :: l, 0, 1 :: 0 :: R⟩) rfl (by lenb)).trans <|
                    (reach_one (q' := 0) (t' := ⟨l, w, 1 :: 1 :: 0 :: R⟩) rfl (by lenb)).trans hr
                · show S.length + 3 + (psi ts' (1 :: 1 :: 0 :: R)).length = _
                  rw [hl]; simp only [List.length_cons]; omega
        · rw [apass_one_one] at h; cases h

/-! ## Runs

`runs as` is the word `1^{a₁} 0 1^{a₂} 0 … 0 1^{aₙ}`. -/

def ones (k : Nat) : List Sym := List.replicate k 1

def runs : List Nat → List Sym
  | [] => []
  | [a] => ones a
  | a :: b :: rs => ones a ++ 0 :: runs (b :: rs)

theorem ones_shift : ∀ (n : Nat) (X : List Sym), ones (n + 1) ++ X = ones n ++ 1 :: X
  | 0, _ => rfl
  | n + 1, X => by
    show 1 :: (ones (n + 1) ++ X) = 1 :: (ones n ++ 1 :: X)
    rw [ones_shift n X]

theorem ones_len (n : Nat) : (ones n).length = n := List.length_replicate

/-- A word whose first run is `a ≥ 2` starts with `1 1`. -/
theorem runs_two : ∀ (a : Nat) (rs : List Nat), runs ((a + 2) :: rs) = 1 :: 1 :: runs (a :: rs)
  | _, [] => rfl
  | _, _ :: _ => rfl

theorem one_runs : ∀ (a : Nat) (rs : List Nat), 1 :: runs (a :: rs) = runs ((a + 1) :: rs)
  | _, [] => rfl
  | _, _ :: _ => rfl

/-- A word whose first run is `3k + c`, cut after `3k` cells. -/
theorem runs_split (k c : Nat) : ∀ (rs : List Nat),
    runs ((3 * k + c) :: rs) = ones (3 * k) ++ runs (c :: rs)
  | [] => by
    show ones (3 * k + c) = ones (3 * k) ++ ones c
    simp only [ones]
    induction c with
    | zero => simp
    | succ c ih =>
      rw [show 3 * k + (c + 1) = (3 * k + c) + 1 by omega, List.replicate_succ', ih,
        List.replicate_succ', List.append_assoc]
  | b :: rs => by
    show ones (3 * k + c) ++ 0 :: runs (b :: rs) = ones (3 * k) ++ (ones c ++ 0 :: runs (b :: rs))
    rw [← List.append_assoc]
    congr 1
    simp only [ones]
    induction c with
    | zero => simp
    | succ c ih =>
      rw [show 3 * k + (c + 1) = (3 * k + c) + 1 by omega, List.replicate_succ', ih,
        List.replicate_succ', List.append_assoc]

theorem runs_len_cons2 (a b : Nat) (rs : List Nat) :
    (runs (a :: b :: rs)).length = a + 1 + (runs (b :: rs)).length := by
  show (ones a ++ 0 :: runs (b :: rs)).length = _
  simp only [List.length_append, List.length_cons, ones_len]; omega

/-! ## The right pass

From `Z` on the cell before a run, `C` reads three 1s at a time (`m_tok`, written back as
`0 1 0`) and then what is left of the run: one 1 and a 0, which it passes (`m_one`); two 1s,
`T2`, which turn it (`m_t2`, `m_t2e`); or none, and then the next run: two 1s turn it
(`T0`, `m_t0`) and a single 1 turns it one cell later (`T0′`, `m_t0'`, `m_t0'e`). A run of
`3k + 1` leaves `blk k` behind it, the pair `3 0` leaves `pairblk`. -/

def T : Nat → List Sym
  | 0 => []
  | k + 1 => 1 :: 0 :: 0 :: T k

theorem T_comm : ∀ (k : Nat) (L : List Sym), T k ++ 1 :: 0 :: 0 :: L = 1 :: 0 :: 0 :: (T k ++ L)
  | 0, _ => rfl
  | k + 1, L => by
    show 1 :: 0 :: 0 :: (T k ++ 1 :: 0 :: 0 :: L) = 1 :: 0 :: 0 :: (1 :: 0 :: 0 :: (T k ++ L))
    rw [T_comm k L]

theorem T_len : ∀ k, (T k).length = 3 * k
  | 0 => rfl
  | k + 1 => by
    show (T k).length + 1 + 1 + 1 = 3 * (k + 1)
    rw [T_len k]; omega

def blk (k : Nat) : List Sym := 0 :: 0 :: T k

def pairblk : List Sym := [1, 0, 1, 0, 0]

/-- What the right pass leaves on the left: the cells before the canonical cell, then the blocks of
    the runs it passed. -/
inductive BL : List Sym → Prop
  | base (S : List Sym) : BL (1 :: 0 :: S)
  | blk (k : Nat) {l : List Sym} : BL l → BL (blk k ++ l)
  | pair {l : List Sym} : BL l → BL (pairblk ++ l)

/-- `c` is `c'`, or reaches it. -/
def Reach0 (E : Nat) (c c' : Config 4 2) : Prop := c = c' ∨ Reach E c c'

theorem Reach0.trans {E : Nat} {c c' c'' : Config 4 2} (h1 : Reach0 E c c') (h2 : Reach E c' c'') :
    Reach E c c'' := by
  rcases h1 with rfl | h1
  · exact h2
  · exact h1.trans h2

theorem m_toks {E : Nat} : ∀ (k : Nat) (L r : List Sym), L.length + 3 * k + r.length ≤ E →
    Reach0 E (Z L (ones (3 * k) ++ r)) (Z (T k ++ L) r)
  | 0, _, _, _ => Or.inl rfl
  | k + 1, L, r, hE => by
    have h1 : Reach E (Z L (ones (3 * (k + 1)) ++ r)) (Z (1 :: 0 :: 0 :: L) (ones (3 * k) ++ r)) :=
      m_tok (E := E) L (ones (3 * k) ++ r) (by simp only [List.length_append, ones_len] at *; omega)
    have h2 := m_toks (E := E) k (1 :: 0 :: 0 :: L) r (by simp only [List.length_cons] at *; omega)
    rw [T_comm] at h2
    right
    show Reach E _ (Z (1 :: 0 :: 0 :: (T k ++ L)) r)
    rcases h2 with h2 | h2
    · rw [← h2]; exact h1
    · exact h1.trans h2

inductive CEnd
  | esc
  | t2 (k : Nat) (rest : List Nat)
  | t0 (k b : Nat) (rest : List Nat)
  | t0' (k : Nat) (rest : List Nat)

/-- Where the right pass over `runs as` ends, and the runs it passes on the way. -/
def cpass : List Nat → List Nat × CEnd
  | [] => ([], .esc)
  | [a] => ([], if a % 3 = 2 then .t2 (a / 3) [] else .esc)
  | a :: b :: rest =>
    if a % 3 = 1 then
      ((a :: (cpass (b :: rest)).1), (cpass (b :: rest)).2)
    else if a % 3 = 2 then ([], .t2 (a / 3) (b :: rest))
    else if b = 1 then ([], .t0' (a / 3 - 1) rest)
    else ([], .t0 (a / 3 - 1) b rest)

def AllPos (l : List Nat) : Prop := ∀ a, a ∈ l → 1 ≤ a

theorem AllPos.tail {a : Nat} {l : List Nat} (h : AllPos (a :: l)) : AllPos l :=
  fun x hx => h x (List.mem_cons_of_mem a hx)

theorem AllPos.head {a : Nat} {l : List Nat} (h : AllPos (a :: l)) : 1 ≤ a :=
  h a List.mem_cons_self

theorem nh_of_reach0 {E : Nat} {c c' : Config 4 2} (h : Reach0 E c c') (hc' : ¬ Halts machine c') :
    ¬ Halts machine c := by
  rcases h with rfl | h
  · exact hc'
  · exact not_halts_of_reach h hc'

theorem cpass_nil : cpass [] = ([], .esc) := rfl

theorem cpass_single (a : Nat) : cpass [a] = ([], if a % 3 = 2 then .t2 (a / 3) [] else .esc) := by
  rw [cpass.eq_def]

theorem cpass_pass {a b : Nat} {rest : List Nat} (ha : a % 3 = 1) :
    cpass (a :: b :: rest) = (a :: (cpass (b :: rest)).1, (cpass (b :: rest)).2) := by
  rw [cpass.eq_def]; simp [ha]

theorem cpass_t2 {a b : Nat} {rest : List Nat} (ha : a % 3 = 2) :
    cpass (a :: b :: rest) = ([], .t2 (a / 3) (b :: rest)) := by
  rw [cpass.eq_def]; simp [ha]

theorem cpass_t0' {a : Nat} {rest : List Nat} (ha : a % 3 = 0) :
    cpass (a :: 1 :: rest) = ([], .t0' (a / 3 - 1) rest) := by
  rw [cpass.eq_def]; simp [ha]

theorem cpass_t0 {a b : Nat} {rest : List Nat} (ha : a % 3 = 0) (hb : b ≠ 1) :
    cpass (a :: b :: rest) = ([], .t0 (a / 3 - 1) b rest) := by
  rw [cpass.eq_def]; simp [ha, hb]

/-- What the right pass does, by its outcome. -/
def CSpec (Lb : List Sym) (bs : List Nat) : List Nat × CEnd → Prop
  | (_, .esc) => ¬ Halts machine (Z Lb (runs bs))
  | (pre, .t2 k rest) => bs = pre ++ (3 * k + 2) :: rest ∧ (∀ p, p ∈ pre → p % 3 = 1) ∧
      ∃ Lb', BL Lb' ∧
        (blk k ++ Lb').length + (runs rest).length + 1 =
          Lb.length + (runs bs).length + (if rest = [] then 1 else 0) ∧
        ∀ E, Lb.length + (runs bs).length + (if rest = [] then 1 else 0) ≤ E →
          Reach E (Z Lb (runs bs)) (Al (blk k ++ Lb') (1 :: 1 :: runs rest))
  | (pre, .t0 k b rest) => bs = pre ++ (3 * k + 3) :: b :: rest ∧ 2 ≤ b ∧
      (∀ p, p ∈ pre → p % 3 = 1) ∧
      ∃ S', S'.length + 2 + (runs (3 :: (b - 2) :: rest)).length = Lb.length + (runs bs).length ∧
        ∀ E, Lb.length + (runs bs).length ≤ E →
          Reach E (Z Lb (runs bs)) (Can S' (runs (3 :: (b - 2) :: rest)))
  | (pre, .t0' k rest) => bs = pre ++ (3 * k + 3) :: 1 :: rest ∧ (∀ p, p ∈ pre → p % 3 = 1) ∧
      ∃ Lb', BL Lb' ∧
        (blk k ++ Lb').length + 4 + (runs rest).length =
          Lb.length + (runs bs).length + (if rest = [] then 1 else 0) ∧
        ∀ E, Lb.length + (runs bs).length + (if rest = [] then 1 else 0) ≤ E →
          Reach E (Z Lb (runs bs)) (Al (1 :: 0 :: 1 :: (blk k ++ Lb')) (1 :: 1 :: runs rest))

/-- `T0`, with the left pass after it: it turns at once. -/
theorem m_t0_full {E : Nat} (k : Nat) (L r : List Sym) (hE : (T (k + 1)).length + L.length + r.length + 3 ≤ E) :
    Reach E (Z (T (k + 1) ++ L) (0 :: 1 :: 1 :: r)) (Can (T k ++ L) (1 :: 1 :: 1 :: 0 :: r)) := by
  have h1 := m_t0 (E := E) (T (k + 1) ++ L) r (by simp only [List.length_append] at *; omega)
  have hA : apass (0 :: (T (k + 1) ++ L)) = .turn (T k ++ L) [false] := by
    show apass (0 :: 1 :: 0 :: 0 :: (T k ++ L)) = _
    rw [apass_zero, apass_a4]; rfl
  obtain ⟨h2, _⟩ := apass_turn (E := E) (0 :: (T (k + 1) ++ L)) (1 :: 1 :: 0 :: r) (T k ++ L) [false]
    (by simp only [List.length_cons, List.length_append] at *; omega) hA
  exact h1.trans h2

theorem cpass_spec : ∀ (bs : List Nat) (Lb : List Sym), AllPos bs → BL Lb → CSpec Lb bs (cpass bs)
  | [], Lb, _, _ => by
    rw [cpass_nil]; exact nh_C0 Lb
  | [a], Lb, hp, hL => by
    rw [cpass_single]
    have h3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · rw [if_neg (by omega)]
      obtain ⟨k, rfl⟩ : ∃ k, a = 3 * k := ⟨a / 3, by omega⟩
      have e : runs [3 * k] = ones (3 * k) ++ [] := by
        rw [List.append_nil]; rfl
      show ¬ Halts machine (Z Lb (runs [3 * k]))
      rw [e]
      exact nh_of_reach0 (m_toks (E := Lb.length + 3 * k) k Lb [] (by simp)) (nh_C0 _)
    · rw [if_neg (by omega)]
      obtain ⟨k, rfl⟩ : ∃ k, a = 3 * k + 1 := ⟨a / 3, by omega⟩
      show ¬ Halts machine (Z Lb (runs [3 * k + 1]))
      rw [runs_split]
      exact nh_of_reach0 (m_toks (E := Lb.length + 3 * k + 1) k Lb [1] (by simp))
        (nh_one_end _)
    · rw [if_pos h3]
      obtain ⟨k, rfl⟩ : ∃ k, a = 3 * k + 2 := ⟨a / 3, by omega⟩
      have hk : (3 * k + 2) / 3 = k := by omega
      rw [hk]
      refine ⟨rfl, fun p hp => absurd hp (List.not_mem_nil), Lb, hL, ?_, fun E hE => ?_⟩
      · simp only [blk, List.length_append, List.length_cons, T_len, runs, ones_len,
          List.length_nil, if_pos]
        omega
      · simp only [if_pos] at hE
        have e : runs [3 * k + 2] = ones (3 * k) ++ [1, 1] := by rw [runs_split]; rfl
        rw [e]
        have hlen : (runs [3 * k + 2]).length = 3 * k + 2 := ones_len _
        exact (m_toks (E := E) k Lb [1, 1] (by simp only [List.length_cons, List.length_nil]; omega)).trans
          (m_t2e (E := E) (T k ++ Lb) (by simp only [List.length_append, T_len]; omega))
  | a :: b :: rest, Lb, hp, hL => by
    have h3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hlen := runs_len_cons2 a b rest
    rcases h3 with h3 | h3 | h3
    · -- a run of length `≡ 0`: `T0` or `T0′`
      have ha := hp.head
      obtain ⟨k, rfl⟩ : ∃ k, a = 3 * (k + 1) := ⟨a / 3 - 1, by omega⟩
      have hk : 3 * (k + 1) / 3 - 1 = k := by omega
      have e0 : runs (3 * (k + 1) :: b :: rest) = ones (3 * (k + 1)) ++ 0 :: runs (b :: rest) := rfl
      have htok := m_toks (E := Lb.length + (runs (3 * (k + 1) :: b :: rest)).length + 1) (k + 1) Lb
        (0 :: runs (b :: rest)) (by rw [hlen]; simp only [List.length_cons]; omega)
      by_cases hb : b = 1
      · subst hb
        rw [cpass_t0' h3, hk]
        refine ⟨rfl, fun p hp => absurd hp (List.not_mem_nil), Lb, hL, ?_, fun E hE => ?_⟩
        · rw [hlen]
          cases rest with
          | nil => simp [blk, T_len, runs, ones]; omega
          | cons c rest =>
            simp only [blk, List.length_append, List.length_cons, T_len, runs,
              ones_len, reduceCtorEq, if_false]
            omega
        · rw [e0]
          have htok' := m_toks (E := E) (k + 1) Lb (0 :: runs (1 :: rest))
            (by rw [hlen] at hE; split at hE <;> simp only [List.length_cons] <;> omega)
          refine htok'.trans ?_
          cases rest with
          | nil =>
            exact m_t0'e (E := E) (T (k + 1) ++ Lb)
              (by simp only [List.length_append, T_len]; rw [hlen] at hE; simp [runs, ones] at hE; omega)
          | cons c rest =>
            exact m_t0' (E := E) (T (k + 1) ++ Lb) (runs (c :: rest))
              (by simp only [List.length_append, T_len]; rw [hlen] at hE
                  simp only [runs_len_cons2, reduceCtorEq, if_false] at hE; omega)
      · rw [cpass_t0 h3 hb, hk]
        have hb2 : 2 ≤ b := by have := hp.tail.head; omega
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
        have hb' : b' + 2 - 2 = b' := by omega
        dsimp only [CSpec]
        rw [hb']
        refine ⟨rfl, hb2, fun p hp => absurd hp (List.not_mem_nil), T k ++ Lb, ?_, fun E hE => ?_⟩
        · rw [hlen, runs_len_cons2, runs_two]
          simp only [List.length_append, List.length_cons, T_len]
          omega
        · rw [e0, runs_two]
          have htok' := m_toks (E := E) (k + 1) Lb (0 :: 1 :: 1 :: runs (b' :: rest))
            (by rw [hlen, runs_two] at hE; simp only [List.length_cons] at *; omega)
          refine htok'.trans ?_
          have := m_t0_full (E := E) k Lb (runs (b' :: rest))
            (by rw [hlen, runs_two] at hE; simp only [List.length_cons, T_len] at *; omega)
          exact this
    · -- a run of length `≡ 1`: passed
      have hc := cpass_pass (b := b) (rest := rest) h3
      obtain ⟨k, rfl⟩ : ∃ k, a = 3 * k + 1 := ⟨a / 3, by omega⟩
      have hk : (3 * k + 1) / 3 = k := by omega
      have ih := cpass_spec (b :: rest) (blk k ++ Lb) hp.tail (BL.blk k hL)
      have e : runs ((3 * k + 1) :: b :: rest) = ones (3 * k) ++ 1 :: 0 :: runs (b :: rest) := by
        rw [runs_split]; rfl
      have hstep : ∀ E, Lb.length + (runs ((3 * k + 1) :: b :: rest)).length ≤ E →
          Reach E (Z Lb (runs ((3 * k + 1) :: b :: rest))) (Z (blk k ++ Lb) (runs (b :: rest))) := by
        intro E hE
        rw [e]
        exact (m_toks (E := E) k Lb (1 :: 0 :: runs (b :: rest))
          (by rw [hlen] at hE; simp only [List.length_cons] at *; omega)).trans
          (m_one (E := E) (T k ++ Lb) (runs (b :: rest))
            (by rw [hlen] at hE; simp only [List.length_append, T_len] at *; omega))
      have hl2 : (blk k ++ Lb).length + (runs (b :: rest)).length =
          Lb.length + (runs ((3 * k + 1) :: b :: rest)).length := by
        rw [hlen]; simp only [blk, List.length_append, List.length_cons, T_len]; omega
      rw [hc]
      rcases hr : cpass (b :: rest) with ⟨pre, r⟩
      rw [hr] at ih
      cases r with
      | esc =>
        exact nh_of_reach0 (Or.inr (hstep _ (Nat.le_refl _))) ih
      | t2 k' rest' =>
        obtain ⟨hbs, hpre, Lb', hL', hl', hR⟩ := ih
        refine ⟨by rw [hbs]; rfl, ?_, Lb', hL', by rw [hl', hl2], fun E hE => ?_⟩
        · intro p hp'
          rcases List.mem_cons.mp hp' with rfl | hp'
          · omega
          · exact hpre p hp'
        · exact (hstep E (by omega)).trans (hR E (by rw [hl2]; exact hE))
      | t0 k' b' rest' =>
        obtain ⟨hbs, hb', hpre, S', hl', hR⟩ := ih
        refine ⟨by rw [hbs]; rfl, hb', ?_, S', by rw [hl', hl2], fun E hE => ?_⟩
        · intro p hp'
          rcases List.mem_cons.mp hp' with rfl | hp'
          · omega
          · exact hpre p hp'
        · exact (hstep E hE).trans (hR E (by rw [hl2]; exact hE))
      | t0' k' rest' =>
        obtain ⟨hbs, hpre, Lb', hL', hl', hR⟩ := ih
        refine ⟨by rw [hbs]; rfl, ?_, Lb', hL', by rw [hl', hl2], fun E hE => ?_⟩
        · intro p hp'
          rcases List.mem_cons.mp hp' with rfl | hp'
          · omega
          · exact hpre p hp'
        · exact (hstep E (by omega)).trans (hR E (by rw [hl2]; exact hE))
    · -- a run of length `≡ 2`: `T2`
      rw [cpass_t2 h3]
      obtain ⟨k, rfl⟩ : ∃ k, a = 3 * k + 2 := ⟨a / 3, by omega⟩
      have hk : (3 * k + 2) / 3 = k := by omega
      rw [hk]
      refine ⟨rfl, fun p hp => absurd hp (List.not_mem_nil), Lb, hL, ?_, fun E hE => ?_⟩
      · rw [hlen]
        simp only [blk, List.length_append, List.length_cons, T_len, reduceCtorEq, if_false]
        omega
      · simp only [reduceCtorEq, if_false] at hE
        have e : runs ((3 * k + 2) :: b :: rest) = ones (3 * k) ++ 1 :: 1 :: 0 :: runs (b :: rest) := by
          rw [runs_split]; rfl
        rw [e]
        exact (m_toks (E := E) k Lb (1 :: 1 :: 0 :: runs (b :: rest))
          (by rw [hlen] at hE; simp only [List.length_cons] at *; omega)).trans
          (m_t2 (E := E) (T k ++ Lb) (runs (b :: rest))
            (by rw [hlen] at hE; simp only [List.length_append, T_len] at *; omega))

/-! ## The left pass on run lengths

The tokens of a left pass add to the first run of the right half: `false` (a `1`) lengthens it,
`true` (`1 1 0`) starts a new first run of two. `trun ts rs` is the new list of runs. On the left
it passes over blocks of the right pass, and a block `0 0 (1 0 0)^k` with `k ≥ 1` turns it after
two `false`s, so the number of leading `false`s, `lead ts`, is even. -/

def trun : List Bool → List Nat → List Nat
  | [], rs => rs
  | false :: ts, [] => trun ts [1]
  | false :: ts, a :: rs => trun ts ((a + 1) :: rs)
  | true :: ts, [] => trun ts [2, 0]
  | true :: ts, a :: rs => trun ts (2 :: a :: rs)

theorem runs_trun : ∀ (ts : List Bool) (rs : List Nat), runs (trun ts rs) = psi ts (runs rs)
  | [], _ => rfl
  | false :: ts, [] => runs_trun ts [1]
  | false :: ts, a :: rs => by
    show runs (trun ts ((a + 1) :: rs)) = psi ts (1 :: runs (a :: rs))
    rw [runs_trun ts, one_runs]
  | true :: ts, [] => runs_trun ts [2, 0]
  | true :: ts, a :: rs => runs_trun ts (2 :: a :: rs)

def lead : List Bool → Nat
  | false :: ts => lead ts + 1
  | _ => 0

/-- The last run, `0` for none. -/
def lst : List Nat → Nat
  | [] => 0
  | [a] => a
  | _ :: b :: rs => lst (b :: rs)

theorem lst_cons (p : Nat) : ∀ (l : List Nat), l ≠ [] → lst (p :: l) = lst l
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

theorem lst_append_cons : ∀ (pre : List Nat) (x : Nat) (rest : List Nat),
    lst (pre ++ x :: rest) = lst (x :: rest)
  | [], _, _ => rfl
  | p :: pre, x, rest => by
    show lst (p :: (pre ++ x :: rest)) = _
    rw [lst_cons p _ (by cases pre <;> simp), lst_append_cons pre x rest]

theorem trun_shape : ∀ (ts : List Bool) (a : Nat) (rs : List Nat),
    ∃ x xs, trun ts (a :: rs) = x :: (xs ++ rs)
  | [], a, _ => ⟨a, [], rfl⟩
  | false :: ts, a, rs => trun_shape ts (a + 1) rs
  | true :: ts, a, rs => by
    obtain ⟨x, xs, e⟩ := trun_shape ts 2 (a :: rs)
    refine ⟨x, xs ++ [a], ?_⟩
    show trun ts (2 :: a :: rs) = _
    rw [e, List.append_assoc]; rfl

theorem lst_shape (x : Nat) : ∀ (xs rs : List Nat), rs ≠ [] → lst (x :: (xs ++ rs)) = lst rs
  | [], rs, h => lst_cons x rs h
  | y :: xs, rs, h => by
    show lst (x :: y :: (xs ++ rs)) = _
    rw [lst_cons x _ (List.cons_ne_nil _ _)]
    exact lst_shape y xs rs h

theorem lst_trun_long (ts : List Bool) (a b : Nat) (rs : List Nat) :
    lst (trun ts (a :: b :: rs)) = lst (b :: rs) := by
  obtain ⟨x, xs, e⟩ := trun_shape ts a (b :: rs)
  rw [e]
  exact lst_shape x xs _ (List.cons_ne_nil _ _)

theorem lst_trun_single : ∀ (ts : List Bool) (c : Nat), lst (trun ts [c]) = c + lead ts
  | [], _ => rfl
  | false :: ts, c => by
    show lst (trun ts [c + 1]) = c + (lead ts + 1)
    rw [lst_trun_single ts (c + 1)]; omega
  | true :: ts, c => lst_trun_long ts 2 c []

theorem trun_pos : ∀ (ts : List Bool) (a : Nat) (rs : List Nat), AllPos (a :: rs) →
    AllPos (trun ts (a :: rs))
  | [], _, _, h => h
  | false :: ts, a, rs, h => trun_pos ts (a + 1) rs (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact h x (List.mem_cons_of_mem a hx))
  | true :: ts, a, rs, h => trun_pos ts 2 (a :: rs) (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact h x hx)

theorem apass_T_succ (k : Nat) (X : List Sym) : apass (T (k + 1) ++ X) = .turn (T k ++ X) [] :=
  apass_a4 (T k ++ X)

theorem apass_blk_succ (k : Nat) (X : List Sym) :
    apass (blk (k + 1) ++ X) = .turn (T k ++ X) [false, false] := by
  show apass (0 :: 0 :: (T (k + 1) ++ X)) = _
  rw [apass_zero, apass_zero, apass_T_succ]; rfl

theorem apass_blk_zero (X : List Sym) :
    apass (blk 0 ++ X) = ((apass X).cons false).cons false := by
  show apass (0 :: 0 :: X) = _
  rw [apass_zero, apass_zero]

theorem BL_lead {l : List Sym} (h : BL l) : ∀ {S : List Sym} {ts : List Bool},
    apass l = .turn S ts → lead ts % 2 = 0 := by
  induction h with
  | base S0 =>
    intro S ts e
    cases S0 with
    | nil => rw [apass_one_zero_nil] at e; cases e
    | cons z S' =>
      rcases sym_cases z with rfl | rfl
      · rw [apass_a4] at e
        simp only [AEnd.turn.injEq] at e
        obtain ⟨_, rfl⟩ := e
        rfl
      · rw [apass_a3] at e
        obtain ⟨ts', rfl, _⟩ := cons_turn e
        rfl
  | blk k _ ih =>
    intro S ts e
    cases k with
    | zero =>
      rw [apass_blk_zero] at e
      obtain ⟨ts1, rfl, e1⟩ := cons_turn e
      obtain ⟨ts2, rfl, e2⟩ := cons_turn e1
      have := ih e2
      show (lead ts2 + 1 + 1) % 2 = 0
      omega
    | succ k =>
      rw [apass_blk_succ] at e
      simp only [AEnd.turn.injEq] at e
      obtain ⟨_, rfl⟩ := e
      rfl
  | pair _ _ =>
    intro S ts e
    have e' : apass (pairblk ++ _) = _ := e
    rw [show pairblk ++ _ = 1 :: 0 :: 1 :: 0 :: 0 :: _ from rfl, apass_a3] at e'
    obtain ⟨ts', rfl, _⟩ := cons_turn e'
    rfl

theorem blk_lead {k : Nat} {Lb' S : List Sym} {ts : List Bool} (hL : BL Lb')
    (e : apass (blk k ++ Lb') = .turn S ts) : 2 ≤ lead ts ∧ lead ts % 2 = 0 := by
  refine ⟨?_, BL_lead (BL.blk k hL) e⟩
  cases k with
  | zero =>
    rw [apass_blk_zero] at e
    obtain ⟨ts1, rfl, e1⟩ := cons_turn e
    obtain ⟨ts2, rfl, _⟩ := cons_turn e1
    show 2 ≤ lead ts2 + 1 + 1
    omega
  | succ k =>
    rw [apass_blk_succ] at e
    simp only [AEnd.turn.injEq] at e
    obtain ⟨_, rfl⟩ := e
    show 2 ≤ 2
    exact Nat.le_refl _

/-! ## The potential

A halting run grows its tape only when the right pass meets the end of the tape in two ways: a
last run of `2` (`T2`) or a last run of `1` after a run of length `≡ 0` (`T0′`). Each grows it
by one cell and leaves a last run that cannot grow it again for as long: `f` of the last run
bounds the growth still to come. -/

def f (L : Nat) : Nat := if L % 2 = 1 then 2 else if L = 2 then 1 else 0

def pot (as : List Nat) : Nat := f (lst as)

theorem f_le (x y : Nat) (hy : 3 ≤ y) (hp : y % 2 = x % 2) : f y ≤ f x := by
  unfold f
  by_cases hx : x % 2 = 1
  · rw [if_pos hx, if_pos (by omega)]; exact Nat.le_refl _
  · rw [if_neg (show ¬ y % 2 = 1 by omega), if_neg (show ¬ y = 2 by omega)]
    exact Nat.zero_le _

theorem f_le_sub (b : Nat) (hb : 2 ≤ b) (h4 : b ≠ 4) : f (b - 2) ≤ f b := by
  by_cases h3 : 5 ≤ b
  · exact f_le b (b - 2) (by omega) (by omega)
  · have : b = 2 ∨ b = 3 := by omega
    rcases this with rfl | rfl <;> decide

/-- The runs of a canonical configuration: all positive, or the pair `3 0` the right pass leaves
    as `T0` meets a run of two, ahead of positive runs. -/
def Inv (as : List Nat) : Prop := AllPos as ∨ ∃ rs, as = 3 :: 0 :: rs ∧ AllPos rs

def lenC (S : List Sym) (as : List Nat) : Nat := S.length + 2 + (runs as).length

theorem AllPos.suffix {pre l : List Nat} (h : AllPos (pre ++ l)) : AllPos l :=
  fun a ha => h a (List.mem_append_right pre ha)

/-- After a stretch to the start of a left pass, the run never halts, halts, or turns. -/
theorem via_apass {E : Nat} {c : Config 4 2} {l R : List Sym} (h : Reach E c (Al l R))
    (hE : l.length + R.length ≤ E + 1) :
    ¬ Halts machine c ∨ (∃ t, Reach E c (.halted t)) ∨
      ∃ S' ts, apass l = .turn S' ts ∧ Reach E c (Can S' (psi ts R)) ∧
        S'.length + 3 + (psi ts R).length = l.length + R.length := by
  rcases hA : apass l with _ | _ | ⟨S', ts⟩
  · obtain ⟨t, ht⟩ := apass_halt (E := E) l R hE hA
    exact Or.inr (Or.inl ⟨t, h.trans ht⟩)
  · exact Or.inl (not_halts_of_reach h (apass_esc l R hA))
  · obtain ⟨hr, hl⟩ := apass_turn (E := E) l R S' ts hE hA
    exact Or.inr (Or.inr ⟨S', ts, rfl, h.trans hr, hl⟩)

theorem lenC_pair (S : List Sym) (b : Nat) (rs : List Nat) :
    lenC S (3 :: 0 :: b :: rs) = S.length + 7 + (runs (b :: rs)).length := by
  unfold lenC
  rw [runs_len_cons2, runs_len_cons2]
  omega

theorem nh_30 (S : List Sym) : ¬ Halts machine (Can S (runs [3, 0])) :=
  not_halts_of_reach (E := S.length + 6)
    (m_tok (1 :: 0 :: S) [0] (by simp only [List.length_cons, List.length_nil]; omega))
    (nh_zero_end _)

/-- A canonical configuration on positive runs, or the pair `3 0` passed: the right pass from a
    `BL` left half. -/
theorem start (S : List Sym) (as : List Nat) (hI : Inv as) :
    ¬ Halts machine (Can S (runs as)) ∨
      ∃ Lb bs, BL Lb ∧ AllPos bs ∧ lst bs = lst as ∧
        Lb.length + (runs bs).length = lenC S as ∧
        ∀ E, lenC S as ≤ E → Reach0 E (Can S (runs as)) (Z Lb (runs bs)) := by
  rcases hI with hp | ⟨rs, rfl, hp⟩
  · exact Or.inr ⟨1 :: 0 :: S, as, BL.base S, hp, rfl, by simp only [lenC, List.length_cons],
      fun _ _ => Or.inl rfl⟩
  · cases rs with
    | nil => exact Or.inl (nh_30 S)
    | cons b rs =>
      refine Or.inr ⟨pairblk ++ 1 :: 0 :: S, b :: rs, BL.pair (BL.base S), hp, rfl, ?_, fun E hE => ?_⟩
      · rw [lenC_pair]; simp only [pairblk, List.length_append, List.length_cons, List.length_nil]
        omega
      · rw [lenC_pair] at hE
        right
        show Reach E (Z (1 :: 0 :: S) (1 :: 1 :: 1 :: 0 :: 0 :: runs (b :: rs)))
          (Z (1 :: 0 :: 1 :: 0 :: 0 :: 1 :: 0 :: S) (runs (b :: rs)))
        exact (m_tok (E := E) (1 :: 0 :: S) (0 :: 0 :: runs (b :: rs))
          (by simp only [List.length_cons] at *; omega)).trans
          (m_zz (E := E) (1 :: 0 :: 0 :: 1 :: 0 :: S) (runs (b :: rs))
            (by simp only [List.length_cons] at *; omega))

theorem nh_four (S : List Sym) : ¬ Halts machine (Can S (runs [4])) := by
  have h := cpass_spec [4] (1 :: 0 :: S) (fun a ha => by
    rcases List.mem_singleton.mp ha with rfl; omega) (BL.base S)
  rw [cpass_single] at h
  exact h

theorem nh_32 (S : List Sym) : ¬ Halts machine (Can S (runs [3, 2])) := by
  have h := cpass_spec [3, 2] (1 :: 0 :: S) (fun a ha => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl <;> omega) (BL.base S)
  rw [cpass_t0 (by decide) (by decide)] at h
  obtain ⟨_, _, _, S', _, hR⟩ := h
  exact not_halts_of_reach (hR _ (Nat.le_refl _)) (nh_30 S')

/-! ## One round

From a canonical configuration the right pass and then the left pass give a canonical
configuration again, a halt, or a run that never halts. Every configuration on the way stores at
most `lenC + pot` cells, and the next canonical configuration's `lenC + pot` is no larger. -/

/-- The runs `1 1` and then `runs rest` make. -/
def bump2 : List Nat → List Nat
  | [] => [2]
  | c :: r => (c + 2) :: r

theorem runs_bump2 : ∀ (rest : List Nat), runs (bump2 rest) = 1 :: 1 :: runs rest
  | [] => rfl
  | c :: r => runs_two c r

theorem bump2_pos : ∀ (rest : List Nat), AllPos rest → AllPos (bump2 rest)
  | [], _ => fun a ha => by rcases List.mem_singleton.mp ha with rfl; omega
  | c :: r, h => fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact h.tail a ha

theorem finish_turn {E : Nat} {c : Config 4 2} {S' : List Sym} {ts : List Bool} {rest : List Nat}
    (hr : Reach E c (Can S' (psi ts (1 :: 1 :: runs rest)))) (hp : AllPos rest) :
    Inv (trun ts (bump2 rest)) ∧ Reach E c (Can S' (runs (trun ts (bump2 rest)))) ∧
      lenC S' (trun ts (bump2 rest)) = S'.length + 2 + (psi ts (1 :: 1 :: runs rest)).length := by
  have e : runs (trun ts (bump2 rest)) = psi ts (1 :: 1 :: runs rest) := by
    rw [runs_trun, runs_bump2]
  refine ⟨Or.inl ?_, by rw [e]; exact hr, by unfold lenC; rw [e]⟩
  cases rest with
  | nil => exact trun_pos ts 2 [] (bump2_pos [] hp)
  | cons c r => exact trun_pos ts (c + 2) r (bump2_pos (c :: r) hp)

theorem inv_t0 (b : Nat) (rest : List Nat) (hb : 2 ≤ b) (hr : AllPos rest) :
    Inv (3 :: (b - 2) :: rest) := by
  by_cases h2 : b = 2
  · subst h2; exact Or.inr ⟨rest, rfl, hr⟩
  · refine Or.inl fun a ha => ?_
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · rcases List.mem_cons.mp ha with rfl | ha
      · omega
      · exact hr a ha

def RoundOut (S : List Sym) (as : List Nat) : Prop :=
  ¬ Halts machine (Can S (runs as)) ∨
    (∃ t, Reach (lenC S as + pot as) (Can S (runs as)) (.halted t)) ∨
    ∃ S' as', Inv as' ∧ Reach (lenC S as + pot as) (Can S (runs as)) (Can S' (runs as')) ∧
      lenC S' as' + pot as' ≤ lenC S as + pot as

theorem pot_trun_single (ts : List Bool) (c : Nat) : pot (trun ts [c]) = f (c + lead ts) := by
  unfold pot; rw [lst_trun_single]

theorem pot_trun_long (ts : List Bool) (a b : Nat) (rs : List Nat) :
    pot (trun ts (a :: b :: rs)) = f (lst (b :: rs)) := by
  unfold pot; rw [lst_trun_long]

theorem round (S : List Sym) (as : List Nat) (hI : Inv as) : RoundOut S as := by
  rcases start S as hI with hn | ⟨Lb, bs, hL, hp, hlst, hlen, hR0⟩
  · exact Or.inl hn
  have hpot : pot as = f (lst bs) := by unfold pot; rw [hlst]
  have hspec := cpass_spec bs Lb hp hL
  rcases hc : cpass bs with ⟨pre, out⟩
  rw [hc] at hspec
  cases out with
  | esc => exact Or.inl (nh_of_reach0 (hR0 _ (Nat.le_refl _)) hspec)
  | t2 k rest =>
    obtain ⟨hbs, _, Lb', hL', hl', hR⟩ := hspec
    have hrp : AllPos rest := by
      have h := hp; rw [hbs] at h; exact h.suffix.tail
    have hlb : lst bs = lst ((3 * k + 2) :: rest) := by rw [hbs, lst_append_cons]
    have hA : ∀ E, lenC S as + (if rest = [] then 1 else 0) ≤ E →
        Reach E (Can S (runs as)) (Al (blk k ++ Lb') (1 :: 1 :: runs rest)) :=
      fun E hE => Reach0.trans (hR0 E (by omega)) (hR E (by omega))
    cases rest with
    | nil =>
      simp only [if_pos] at hl' hA
      cases k with
      | succ k =>
        left
        obtain ⟨hr, _⟩ := apass_turn (E := lenC S as + 1) _ (1 :: 1 :: runs []) _ _
          (by simp only [List.length_cons, runs, List.length_nil] at hl' ⊢
              omega) (apass_blk_succ k Lb')
        exact not_halts_of_reach ((hA _ (Nat.le_refl _)).trans hr) (nh_four _)
      | zero =>
        have hp1 : pot as = 1 := by rw [hpot, hlb]; rfl
        rcases via_apass (hA (lenC S as + pot as) (by omega))
          (by simp only [List.length_cons, runs, List.length_nil] at hl' ⊢
              omega) with hn | ht | ⟨S', ts, hts, hr, hl⟩
        · exact Or.inl hn
        · exact Or.inr (Or.inl ht)
        · obtain ⟨hI', hr', hlc⟩ := finish_turn hr hrp
          refine Or.inr (Or.inr ⟨S', _, hI', hr', ?_⟩)
          obtain ⟨h2, hev⟩ := blk_lead hL' hts
          have hp' : pot (trun ts (bump2 [])) = 0 := by
            rw [show bump2 [] = [2] from rfl, pot_trun_single]
            unfold f; rw [if_neg (by omega), if_neg (by omega)]
          rw [hp', hlc, hp1]
          simp only [List.length_cons, runs, List.length_nil] at hl hl' ⊢
          omega
    | cons c r =>
      simp only [reduceCtorEq, if_false, Nat.add_zero] at hl' hA
      rcases via_apass (hA (lenC S as + pot as) (by omega))
        (by simp only [List.length_cons] at hl' ⊢; omega) with hn | ht | ⟨S', ts, hts, hr, hl⟩
      · exact Or.inl hn
      · exact Or.inr (Or.inl ht)
      · obtain ⟨hI', hr', hlc⟩ := finish_turn hr hrp
        refine Or.inr (Or.inr ⟨S', _, hI', hr', ?_⟩)
        obtain ⟨h2, hev⟩ := blk_lead hL' hts
        have hle : pot (trun ts (bump2 (c :: r))) ≤ pot as := by
          rw [hpot, hlb]
          cases r with
          | nil =>
            rw [show bump2 [c] = [c + 2] from rfl, pot_trun_single]
            exact f_le c _ (by omega) (by omega)
          | cons d r' =>
            rw [show bump2 (c :: d :: r') = (c + 2) :: d :: r' from rfl, pot_trun_long]
            exact Nat.le_refl _
        have hlc' : lenC S' (trun ts (bump2 (c :: r))) = lenC S as := by
          rw [hlc]; simp only [List.length_cons] at hl hl' ⊢; omega
        omega
  | t0' k rest =>
    obtain ⟨hbs, _, Lb', hL', hl', hR⟩ := hspec
    have hrp : AllPos rest := by
      have h := hp; rw [hbs] at h; exact h.suffix.tail.tail
    have hlb : lst bs = lst (1 :: rest) := by rw [hbs, lst_append_cons]; rfl
    have hA : ∀ E, lenC S as + (if rest = [] then 1 else 0) ≤ E →
        Reach E (Can S (runs as)) (Al (1 :: 0 :: 1 :: (blk k ++ Lb')) (1 :: 1 :: runs rest)) :=
      fun E hE => Reach0.trans (hR0 E (by omega)) (hR E (by omega))
    have hlead : ∀ {S' ts}, apass (1 :: 0 :: 1 :: (blk k ++ Lb')) = .turn S' ts → lead ts = 0 := by
      intro S' ts e
      rw [apass_a3] at e
      obtain ⟨ts', rfl, _⟩ := cons_turn e
      rfl
    cases rest with
    | nil =>
      simp only [if_pos] at hl' hA
      have hp2 : pot as = 2 := by rw [hpot, hlb]; rfl
      rcases via_apass (hA (lenC S as + pot as) (by omega))
        (by simp only [List.length_cons, runs, List.length_nil] at hl' ⊢
            omega) with hn | ht | ⟨S', ts, hts, hr, hl⟩
      · exact Or.inl hn
      · exact Or.inr (Or.inl ht)
      · obtain ⟨hI', hr', hlc⟩ := finish_turn hr hrp
        refine Or.inr (Or.inr ⟨S', _, hI', hr', ?_⟩)
        have hp' : pot (trun ts (bump2 [])) = 1 := by
          rw [show bump2 [] = [2] from rfl, pot_trun_single, hlead hts]; rfl
        rw [hp', hlc, hp2]
        simp only [List.length_cons, runs, List.length_nil] at hl hl' ⊢
        omega
    | cons c r =>
      simp only [reduceCtorEq, if_false, Nat.add_zero] at hl' hA
      rcases via_apass (hA (lenC S as + pot as) (by omega))
        (by simp only [List.length_cons] at hl' ⊢; omega) with hn | ht | ⟨S', ts, hts, hr, hl⟩
      · exact Or.inl hn
      · exact Or.inr (Or.inl ht)
      · obtain ⟨hI', hr', hlc⟩ := finish_turn hr hrp
        refine Or.inr (Or.inr ⟨S', _, hI', hr', ?_⟩)
        have hle : pot (trun ts (bump2 (c :: r))) ≤ pot as := by
          rw [hpot, hlb]
          cases r with
          | nil =>
            rw [show bump2 [c] = [c + 2] from rfl, pot_trun_single, hlead hts]
            have := hrp.head
            exact f_le c _ (by omega) (by omega)
          | cons d r' =>
            rw [show bump2 (c :: d :: r') = (c + 2) :: d :: r' from rfl, pot_trun_long]
            exact Nat.le_refl _
        have hlc' : lenC S' (trun ts (bump2 (c :: r))) = lenC S as := by
          rw [hlc]; simp only [List.length_cons] at hl hl' ⊢; omega
        omega
  | t0 k b rest =>
    obtain ⟨hbs, hb2, _, S', hl', hR⟩ := hspec
    have hrp : AllPos rest := by
      have h := hp; rw [hbs] at h; exact h.suffix.tail.tail
    have hlb : lst bs = lst (b :: rest) := by rw [hbs, lst_append_cons]; rfl
    have hA : Reach (lenC S as + pot as) (Can S (runs as)) (Can S' (runs (3 :: (b - 2) :: rest))) :=
      Reach0.trans (hR0 _ (by omega)) (hR _ (by omega))
    have hlc : lenC S' (3 :: (b - 2) :: rest) = lenC S as := by unfold lenC at hlen ⊢; omega
    cases rest with
    | nil =>
      by_cases h4 : b = 4
      · subst h4
        exact Or.inl (not_halts_of_reach hA (nh_32 S'))
      · refine Or.inr (Or.inr ⟨S', _, inv_t0 b [] hb2 hrp, hA, ?_⟩)
        have hle : pot [3, b - 2] ≤ pot as := by
          rw [hpot, hlb]; exact f_le_sub b hb2 h4
        omega
    | cons c r =>
      refine Or.inr (Or.inr ⟨S', _, inv_t0 b (c :: r) hb2 hrp, hA, ?_⟩)
      have hle : pot (3 :: (b - 2) :: c :: r) ≤ pot as := by
        rw [hpot, hlb]; exact Nat.le_refl _
      omega

/-! ## Halting runs from a canonical configuration -/

theorem Good.mono {E E' : Nat} {c : Config 4 2} (h : Good E c) (hE : E ≤ E') : Good E' c :=
  fun i q t e => Nat.le_trans (h i q t e) hE

theorem canon_good : ∀ (N n : Nat) (S : List Sym) (as : List Nat) (E : Nat), n < N → Inv as →
    lenC S as + pot as ≤ E → (run machine n (Can S (runs as))).isHalted = true →
    Good E (Can S (runs as))
  | 0, _, _, _, _, hn, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | N + 1, n, S, as, E, hn, hI, hE, hh => by
    rcases round S as hI with hnh | ⟨t, ht⟩ | ⟨S', as', hI', hr, hle⟩
    · exact absurd ⟨n, hh⟩ hnh
    · exact good_of_reach_halted (ht.mono hE)
    · obtain ⟨k', hk', hh'⟩ := halt_after hr hh
      exact good_of_reach (hr.mono hE)
        (canon_good N k' S' as' E (Nat.lt_of_lt_of_le hk' (Nat.le_of_lt_succ hn)) hI'
          (Nat.le_trans hle hE) hh')

/-! ## The first growth

Until a halting run first grows its tape no configuration stores more cells than the start.
Growth to the left never happens in a halting run, since every configuration with a blank left
half but `B` on a `1` is in `N`; growth to the right is `C` or `D` stepping off the right end,
and only `C` on a `1` does not run off for ever. Three steps later `A` starts a left pass in
front of `1 1`, which turns into a canonical configuration. -/

theorem f_le_two (L : Nat) : f L ≤ 2 := by
  unfold f
  by_cases h1 : L % 2 = 1
  · rw [if_pos h1]; exact Nat.le_refl _
  · rw [if_neg h1]
    by_cases h2 : L = 2
    · rw [if_pos h2]; decide
    · rw [if_neg h2]; decide

theorem grow_good (l : List Sym) (k : Nat)
    (hh : (run machine k (.running 2 ⟨l, 1, []⟩)).isHalted = true) :
    Good (l.length + 3) (.running 2 ⟨l, 1, []⟩) := by
  cases l with
  | nil =>
    exfalso
    have hr : Reach 1 (.running 2 ⟨[], 1, []⟩) (.running 0 ⟨[], 0, [1]⟩) :=
      (reach_one (q' := 0) (t' := ⟨[0], 0, []⟩) rfl (by decide)).trans
        (reach_one (q' := 0) (t' := ⟨[], 0, [1]⟩) rfl (by decide))
    exact not_halts_of_reach hr (nh_left [1] (by decide)) ⟨k, hh⟩
  | cons y l =>
    have hr : Reach (l.length + 2) (.running 2 ⟨y :: l, 1, []⟩) (Al (y :: l) [1, 1]) :=
      (reach_one (q' := 0) (t' := ⟨0 :: y :: l, 0, []⟩) rfl (by simp [len])).trans <|
      (reach_one (q' := 0) (t' := ⟨y :: l, 0, [1]⟩) rfl (by simp [len])).trans <|
      (reach_one (q' := 0) (t' := ⟨l, y, [1, 1]⟩) rfl (by simp [len]))
    rcases via_apass hr (by simp only [List.length_cons, List.length_nil]; omega) with
      hn | ⟨t, ht⟩ | ⟨S', ts, _, hr', hl⟩
    · exact absurd ⟨k, hh⟩ hn
    · exact good_of_reach_halted (ht.mono (by simp only [List.length_cons]; omega))
    · have e : (1 :: 1 :: runs [] : List Sym) = [1, 1] := rfl
      rw [← e] at hr' hl
      obtain ⟨hI', hr'', hlc⟩ := finish_turn hr' (fun a ha => absurd ha (List.not_mem_nil))
      obtain ⟨k', hk', hh'⟩ := halt_after hr'' hh
      refine good_of_reach (hr''.mono (by simp only [List.length_cons]; omega))
        (canon_good (k' + 1) k' S' _ _ (Nat.lt_succ_self _) hI' ?_ hh')
      have := f_le_two (lst (trun ts (bump2 [])))
      unfold pot
      rw [hlc]
      simp only [List.length_cons, List.length_nil, runs] at hl ⊢
      omega

theorem halted_of_step {c : Config 4 2} {k : Nat} (hh : (run machine (k + 1) c).isHalted = true) :
    (run machine k (step machine c)).isHalted = true := by
  have e : run machine (k + 1) c = run machine k (step machine c) := by
    rw [show k + 1 = 1 + k from Nat.add_comm k 1, run_add]; rfl
  rw [← e]; exact hh

theorem good_step {E : Nat} {q q' : Fin 4} {t t' : Tape 2}
    (h : step machine (.running q t) = .running q' t') (hl : len t ≤ E)
    (hg : Good E (.running q' t')) : Good E (.running q t) :=
  good_of_reach (reach_one h hl) hg

theorem good_last {E : Nat} {q : Fin 4} {t t' : Tape 2}
    (h : step machine (.running q t) = .halted t') (hl : len t ≤ E) : Good E (.running q t) :=
  good_of_reach_halted (reach_halt h hl)

/-- **Every halting run stores at most three cells more than it starts with.** -/
theorem halting_good : ∀ (k : Nat) (q : Fin 4) (t : Tape 2) (B : Nat), len t ≤ B →
    (run machine k (.running q t)).isHalted = true → Good (B + 3) (.running q t)
  | 0, _, _, _, _, hh => absurd hh Bool.false_ne_true
  | k + 1, q, ⟨l, h, r⟩, B, hB, hh => by
    have hs := halted_of_step hh
    have hB3 : len ⟨l, h, r⟩ ≤ B + 3 := Nat.le_trans hB (Nat.le_add_right B 3)
    rcases state_cases q with rfl | rfl | rfl | rfl
    · -- `A`
      cases l with
      | nil => exact absurd ⟨k + 1, hh⟩ (nh_left r (q := 0) (h := h) (fun hc => absurd hc.1 (by decide)))
      | cons y l =>
        rcases sym_cases h with rfl | rfl
        · exact good_step (step_A0 (y :: l) r) hB3 (halting_good k _ _ B
            (by simp only [len, List.length_cons, List.tail_cons] at hB ⊢; omega)
            (by rw [step_A0] at hs; exact hs))
        · exact good_step (step_A1 (y :: l) r) hB3 (halting_good k _ _ B
            (by simp only [len, List.length_cons, List.tail_cons] at hB ⊢; omega)
            (by rw [step_A1] at hs; exact hs))
    · -- `B`
      rcases sym_cases h with rfl | rfl
      · cases l with
        | nil => exact absurd ⟨k + 1, hh⟩ (nh_left r (q := 1) (by decide))
        | cons y l =>
          exact good_step (step_B0 (y :: l) r) hB3 (halting_good k _ _ B
            (by simp only [len, List.length_cons, List.tail_cons] at hB ⊢; omega)
            (by rw [step_B0] at hs; exact hs))
      · exact good_last (step_B1 l r) hB3
    · -- `C`
      cases r with
      | nil =>
        rcases sym_cases h with rfl | rfl
        · exact absurd ⟨k + 1, hh⟩ (nh_C0 l)
        · exact (grow_good l (k + 1) hh).mono (by simp only [len, List.length_nil] at hB; omega)
      | cons y r =>
        rcases sym_cases h with rfl | rfl
        · exact good_step (step_C0 l (y :: r)) hB3 (halting_good k _ _ B
            (by simp only [len, List.length_cons, List.tail_cons] at hB ⊢; omega)
            (by rw [step_C0] at hs; exact hs))
        · exact good_step (step_C1 l (y :: r)) hB3 (halting_good k _ _ B
            (by simp only [len, List.length_cons, List.tail_cons] at hB ⊢; omega)
            (by rw [step_C1] at hs; exact hs))
    · -- `D`
      cases r with
      | nil => exact absurd ⟨k + 1, hh⟩ (nh_D l h)
      | cons y r =>
        rcases sym_cases h with rfl | rfl
        · exact good_step (step_D0 l (y :: r)) hB3 (halting_good k _ _ B
            (by simp only [len, List.length_cons, List.tail_cons] at hB ⊢; omega)
            (by rw [step_D0] at hs; exact hs))
        · exact good_step (step_D1 l (y :: r)) hB3 (halting_good k _ _ B
            (by simp only [len, List.length_cons, List.tail_cons] at hB ⊢; omega)
            (by rw [step_D1] at hs; exact hs))

/-! ## The decider -/

theorem trim_len_le : ∀ (l : List Sym), (Span.trim l).length ≤ l.length
  | [] => Nat.le_refl _
  | x :: xs => by
    have ih := trim_len_le xs
    unfold Span.trim
    by_cases hc : Span.trim xs = [] ∧ x.val = 0
    · rw [if_pos hc]; exact Nat.zero_le _
    · rw [if_neg hc]; exact Nat.succ_le_succ ih

/-- Three cells more than the start stores. -/
def W (_ : Fin 4) (t : Tape 2) : Nat := len t + 3

theorem bounded : SpanBound.Bounded machine W := by
  intro q t hh i q' t' e
  obtain ⟨k, hk⟩ := hh
  have hg := halting_good k q t (len t) (Nat.le_refl _) hk i q' t' e
  have h1 := trim_len_le t'.left
  have h2 := trim_len_le t'.right
  unfold len at hg
  exact ⟨Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ _) hg),
    Nat.le_trans h2 (Nat.le_trans (Nat.le_add_left _ _) hg)⟩

def decider : Fin 4 → Tape 2 → Bool := SpanBound.decide machine W

theorem decided_table : MachineDecidedBy machine decider := SpanBound.machineDecidedBy bounded

theorem code_eq : machine.code = 3745623777 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 3745623777) decider := by
  rw [← code_eq, TM.ofCode_code]; exact decided_table

end Decidability.M4N2.Crawlers.T18
