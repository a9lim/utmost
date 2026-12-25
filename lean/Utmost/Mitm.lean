import Utmost.Closed

/-!
# Closed regular sets of configurations

A `Mitm` ("meet in the middle") classifies a configuration by running one
finite automaton over the tape to the left of the head and another over the
tape to the right, each from its far end toward the head. The class of a
configuration is the pair of automaton states together with the machine state
and the symbol under the head, and a table `nonhalt` marks a set of classes.

`Mitm.check` is a finite test that the marked set is closed under the step
relation and contains no class that halts at once. `Mitm.not_halts_of_check`
is its soundness: every configuration in a marked class runs forever.

This is the non-halting half of a per-machine decision. The certificate is
found by untrusted search (`src/` in the Rust crate) and only checked here.

Automaton states and table indices are plain `Nat` so that a certificate is
data with no proof terms in it; `check` verifies the ranges it relies on.
-/

namespace Utmost

/-- Boolean universal quantifier over `Fin k`, by structural recursion. -/
def allFin : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p ⟨k, Nat.lt_succ_self k⟩ && allFin k (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem allFin_eq_true_iff {k : Nat} {p : Fin k → Bool} :
    allFin k p = true ↔ ∀ i : Fin k, p i = true := by
  induction k with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ k ih =>
    simp only [allFin, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hlast, hrest⟩ i
      by_cases h : i.val < k
      · exact hrest ⟨i.val, h⟩
      · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := by
          apply Fin.ext
          have := i.isLt
          dsimp
          omega
        rw [heq]
        exact hlast
    · intro hall
      exact ⟨hall ⟨k, Nat.lt_succ_self k⟩, fun i => hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩

/-- Two side automata and a marked set of configuration classes.

    Both automata start in state `0`. `dL a x` is the left automaton's state
    after reading symbol `x` from state `a`, and likewise `dR`. `nonhalt a q s b`
    marks the class with left state `a`, machine state `q`, head symbol `s` and
    right state `b`. -/
structure Mitm where
  kL : Nat
  kR : Nat
  dL : Nat → Nat → Nat
  dR : Nat → Nat → Nat
  nonhalt : Nat → Nat → Nat → Nat → Bool

namespace Mitm

/-- State of the left automaton on a left half-tape (stored nearest cell first,
    so the automaton reads the list from its end). -/
def classL {n : Nat} (A : Mitm) : List (Fin n) → Nat
  | [] => 0
  | x :: xs => A.dL (classL A xs) x.val

/-- State of the right automaton on a right half-tape (nearest cell first). -/
def classR {n : Nat} (A : Mitm) : List (Fin n) → Nat
  | [] => 0
  | x :: xs => A.dR (classR A xs) x.val

/-- Whether the configuration `(q, t)` lies in a marked class. -/
def inN {m n : Nat} (A : Mitm) (q : Fin m) (t : Tape n) : Bool :=
  A.nonhalt (A.classL t.left) q.val t.head.val (A.classR t.right)

/-- The automata have a start state, stay inside their state sets, and do not
    notice blank cells at the far end of the tape. The last is what makes the
    class of a tape independent of how many trailing blanks its lists carry,
    and lets the head walk off the stored part of the tape. -/
def wellFormed (A : Mitm) (n : Nat) : Bool :=
  Nat.blt 0 A.kL && Nat.blt 0 A.kR
    && allFin A.kL (fun a => allFin n (fun x => Nat.blt (A.dL a.val x.val) A.kL))
    && allFin A.kR (fun b => allFin n (fun x => Nat.blt (A.dR b.val x.val) A.kR))
    && Nat.beq (A.dL 0 0) 0 && Nat.beq (A.dR 0 0) 0

/-- Every marked class whose right half-tape is `x` followed by a half-tape of
    class `b'` has a step transition, and if that transition moves right, the
    class it leads to is marked. Every right half-tape has this shape (the
    empty one is blank followed by empty), so this also rules out halting. -/
def checkRight {m n : Nat} (A : Mitm) (M : TM m n) : Bool :=
  allFin A.kL fun a => allFin m fun q => allFin n fun s =>
  allFin A.kR fun b' => allFin n fun x =>
    !A.nonhalt a.val q.val s.val (A.dR b'.val x.val) ||
      match M.trans q s with
      | .halt => false
      | .step w .R q' => A.nonhalt (A.dL a.val w.val) q'.val x.val b'.val
      | .step _ .L _ => true

/-- The mirror image of `checkRight` for transitions that move left. -/
def checkLeft {m n : Nat} (A : Mitm) (M : TM m n) : Bool :=
  allFin A.kL fun a' => allFin n fun x => allFin m fun q => allFin n fun s =>
  allFin A.kR fun b =>
    !A.nonhalt (A.dL a'.val x.val) q.val s.val b.val ||
      match M.trans q s with
      | .halt => false
      | .step w .L q' => A.nonhalt a'.val q'.val x.val (A.dR b.val w.val)
      | .step _ .R _ => true

/-- The marked set is closed under `M`'s step relation and halts nowhere. -/
def check {m n : Nat} (A : Mitm) (M : TM m n) : Bool :=
  A.wellFormed n && A.checkRight M && A.checkLeft M

/-- What `wellFormed` says, as propositions. -/
private theorem wellFormed_spec (A : Mitm) (n : Nat) (h : A.wellFormed n = true) :
    0 < A.kL ∧ 0 < A.kR ∧
      (∀ a, a < A.kL → ∀ x : Fin n, A.dL a x.val < A.kL) ∧
      (∀ b, b < A.kR → ∀ x : Fin n, A.dR b x.val < A.kR) ∧
      A.dL 0 0 = 0 ∧ A.dR 0 0 = 0 := by
  simp only [wellFormed, Bool.and_eq_true, allFin_eq_true_iff, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, fun a ha x => h3 ⟨a, ha⟩ x, fun b hb x => h4 ⟨b, hb⟩ x,
    Nat.eq_of_beq_eq_true h5, Nat.eq_of_beq_eq_true h6⟩

/-- What `checkRight` says about one marked class. -/
private theorem checkRight_spec {m n : Nat} (A : Mitm) (M : TM m n)
    (h : A.checkRight M = true)
    (a : Nat) (ha : a < A.kL) (q : Fin m) (s : Fin n) (b' : Nat) (hb : b' < A.kR) (x : Fin n)
    (hN : A.nonhalt a q.val s.val (A.dR b' x.val) = true) :
    M.trans q s ≠ .halt ∧
      ∀ w q', M.trans q s = .step w .R q' → A.nonhalt (A.dL a w.val) q'.val x.val b' = true := by
  simp only [checkRight, allFin_eq_true_iff] at h
  have hc := h ⟨a, ha⟩ q s ⟨b', hb⟩ x
  simp only [hN, Bool.not_true, Bool.false_or] at hc
  cases htr : M.trans q s with
  | halt =>
    rw [htr] at hc
    exact absurd hc Bool.false_ne_true
  | step w d q' =>
    refine ⟨nofun, ?_⟩
    intro w₁ q₁ heq
    injection heq with hw hd hq
    subst hw hd hq
    rw [htr] at hc
    exact hc

/-- What `checkLeft` says about one marked class. -/
private theorem checkLeft_spec {m n : Nat} (A : Mitm) (M : TM m n)
    (h : A.checkLeft M = true)
    (a' : Nat) (ha : a' < A.kL) (x : Fin n) (q : Fin m) (s : Fin n) (b : Nat) (hb : b < A.kR)
    (hN : A.nonhalt (A.dL a' x.val) q.val s.val b = true) :
    M.trans q s ≠ .halt ∧
      ∀ w q', M.trans q s = .step w .L q' → A.nonhalt a' q'.val x.val (A.dR b w.val) = true := by
  simp only [checkLeft, allFin_eq_true_iff] at h
  have hc := h ⟨a', ha⟩ x q s ⟨b, hb⟩
  simp only [hN, Bool.not_true, Bool.false_or] at hc
  cases htr : M.trans q s with
  | halt =>
    rw [htr] at hc
    exact absurd hc Bool.false_ne_true
  | step w d q' =>
    refine ⟨nofun, ?_⟩
    intro w₁ q₁ heq
    injection heq with hw hd hq
    subst hw hd hq
    rw [htr] at hc
    exact hc

/-- The left automaton stays inside its state set on every half-tape. -/
private theorem classL_lt {n : Nat} (A : Mitm) (hk : 0 < A.kL)
    (hd : ∀ a, a < A.kL → ∀ x : Fin n, A.dL a x.val < A.kL) (l : List (Fin n)) :
    A.classL l < A.kL := by
  induction l with
  | nil => exact hk
  | cons x xs ih => exact hd _ ih x

/-- The right automaton stays inside its state set on every half-tape. -/
private theorem classR_lt {n : Nat} (A : Mitm) (hk : 0 < A.kR)
    (hd : ∀ b, b < A.kR → ∀ x : Fin n, A.dR b x.val < A.kR) (r : List (Fin n)) :
    A.classR r < A.kR := by
  induction r with
  | nil => exact hk
  | cons x xs ih => exact hd _ ih x

/-- Every left half-tape is a cell `x` on top of a half-tape `ls`, as far as
    both its class and a move onto it can tell. -/
private theorem left_decomp {n : Nat} [NeZero n] (A : Mitm) (h0 : A.dL 0 0 = 0)
    (l : List (Fin n)) :
    ∃ (x : Fin n) (ls : List (Fin n)),
      A.classL l = A.dL (A.classL ls) x.val ∧
        ∀ (s : Fin n) (r : List (Fin n)),
          Tape.moveLeft { left := l, head := s, right := r } =
            { left := ls, head := x, right := s :: r } := by
  cases l with
  | nil => exact ⟨blank n, [], h0.symm, fun _ _ => rfl⟩
  | cons x ls => exact ⟨x, ls, rfl, fun _ _ => rfl⟩

/-- Every right half-tape is a cell `x` on top of a half-tape `rs`, as far as
    both its class and a move onto it can tell. -/
private theorem right_decomp {n : Nat} [NeZero n] (A : Mitm) (h0 : A.dR 0 0 = 0)
    (r : List (Fin n)) :
    ∃ (x : Fin n) (rs : List (Fin n)),
      A.classR r = A.dR (A.classR rs) x.val ∧
        ∀ (l : List (Fin n)) (s : Fin n),
          Tape.moveRight { left := l, head := s, right := r } =
            { left := s :: l, head := x, right := rs } := by
  cases r with
  | nil => exact ⟨blank n, [], h0.symm, fun _ _ => rfl⟩
  | cons x rs => exact ⟨x, rs, rfl, fun _ _ => rfl⟩

/-- One step from a running configuration in a marked class is a running
    configuration in a marked class. -/
private theorem step_inN {m n : Nat} [NeZero n] (A : Mitm) (M : TM m n)
    (hcheck : A.check M = true) (q : Fin m) (t : Tape n) (hN : A.inN q t = true) :
    ∃ (q' : Fin m) (t' : Tape n),
      step M (.running q t) = .running q' t' ∧ A.inN q' t' = true := by
  simp only [check, Bool.and_eq_true] at hcheck
  obtain ⟨⟨hwf, hR⟩, hL⟩ := hcheck
  obtain ⟨hkL, hkR, hdL, hdR, hL0, hR0⟩ := wellFormed_spec A n hwf
  obtain ⟨xr, rs, hcr, hmr⟩ := right_decomp A hR0 t.right
  obtain ⟨xl, ls, hcl, hml⟩ := left_decomp A hL0 t.left
  have hNr : A.nonhalt (A.classL t.left) q.val t.head.val (A.dR (A.classR rs) xr.val) = true := by
    rw [← hcr]; exact hN
  have hNl : A.nonhalt (A.dL (A.classL ls) xl.val) q.val t.head.val (A.classR t.right) = true := by
    rw [← hcl]; exact hN
  obtain ⟨hnh, hgoR⟩ := checkRight_spec A M hR (A.classL t.left) (classL_lt A hkL hdL _)
    q t.head (A.classR rs) (classR_lt A hkR hdR _) xr hNr
  obtain ⟨_, hgoL⟩ := checkLeft_spec A M hL (A.classL ls) (classL_lt A hkL hdL _) xl
    q t.head (A.classR t.right) (classR_lt A hkR hdR _) hNl
  cases htr : M.trans q t.head with
  | halt => exact absurd htr hnh
  | step w d q' =>
    cases d with
    | R =>
      refine ⟨q', { left := w :: t.left, head := xr, right := rs }, ?_, hgoR w q' htr⟩
      simp only [step, htr, Tape.move]
      rw [hmr]
    | L =>
      refine ⟨q', { left := ls, head := xl, right := w :: t.right }, ?_, hgoL w q' htr⟩
      simp only [step, htr, Tape.move]
      rw [hml]

/-- Soundness of `check`: a configuration in a marked class never halts. -/
theorem not_halts_of_check {m n : Nat} [NeZero n] (A : Mitm) (M : TM m n)
    (hcheck : A.check M = true) (q : Fin m) (t : Tape n)
    (hN : A.inN q t = true) : ¬ HaltsFrom M q t := by
  refine not_halts_of_invariant M
    (fun c => ∃ (q : Fin m) (t : Tape n), c = .running q t ∧ A.inN q t = true)
    ?_ ?_ (.running q t) ⟨q, t, rfl, hN⟩
  · rintro c ⟨q, t, rfl, hN⟩
    exact step_inN A M hcheck q t hN
  · rintro c ⟨q, t, rfl, _⟩
    rfl

/-- How the halves assemble: a checked closed set for the configurations that
    run forever, and a halting proof for all the others, decide the machine. -/
theorem machineDecidedBy_of_check {m n : Nat} [NeZero n] (A : Mitm) (M : TM m n)
    (hcheck : A.check M = true)
    (hhalt : ∀ (q : Fin m) (t : Tape n), A.inN q t = false → HaltsFrom M q t) :
    MachineDecidedBy M (fun q t => !A.inN q t) := by
  intro q t
  show (!A.inN q t) = true ↔ HaltsFrom M q t
  cases hin : A.inN q t with
  | true =>
    constructor
    · intro h
      exact absurd h Bool.false_ne_true
    · intro h
      exact absurd h (not_halts_of_check A M hcheck q t hin)
  | false =>
    constructor
    · intro _
      exact hhalt q t hin
    · intro _
      rfl

/-- A classification read from flat tables: `dL[a·n + x]`, `dR[b·n + x]`, and
    bit `((a·m + q)·n + s)·kR + b` of `bits` for the marked set. This is the
    shape `utmost` emits. -/
def ofTables (m n kL kR : Nat) (dL dR : List Nat) (bits : Nat) : Mitm where
  kL := kL
  kR := kR
  dL := fun a x => dL.getD (a * n + x) 0
  dR := fun b x => dR.getD (b * n + x) 0
  nonhalt := fun a q s b => bits.testBit (((a * m + q) * n + s) * kR + b)

end Mitm

end Utmost
