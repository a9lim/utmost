import Utmost.SpanBound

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
theorem m_t0 {E : Nat} (L r : List Sym) (hE : L.length + r.length + 4 ≤ E) :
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

end Decidability.M4N2.Crawlers.T18
