import Utmost.Exempt

/-!
# A count that falls at the exempt classes

`Utmost/Exempt.lean` lets a rank skip a set `E` of configurations, at the price
of a separate proof that every configuration of `E` halts or enters the closed
set. This module supplies such a proof from a second finite check, for the
case where the runs come back to `E` only a bounded number of times.

The (2,3) machine `---2LB1RB_1LB2RB0RA` is the example. It works like a binary
counter that counts down and is fed by the blanks it takes at the right end of
the tape, so no tuple of weighted-automaton values falls at every step. With
the configurations at that end exempted (B on a blank, blank to the right) a
rank exists, so every run halts, enters the closed set, or gets there. And the
last seven cells before the end bound how often a run can get there again.

The second check is over side automata `B` of its own, finer than those of the
closed set, and a function `g` of their classes:

- `g` does not rise along any class transition, and
- `g` falls along every class transition from a class marked in `B`.

`Descent.check` is that test and `Descent.step_le` what it says about one step.
`Descent.reaches_of_descent` is the consequence: if every run reaches a
stopping set or a marked class of `B`, every run reaches the stopping set,
by induction on `g`. `Descent.reaches_of_rank_descent` joins it to a rank with
exempt classes, and `machineDecidedBy_of_rank_descent` is the decider, the
same simulation as for every certificate of this family.

The two sets of automata meet in `hEB`: an exempt configuration outside the
closed set lies in a marked class of `B`. `Descent.bridge_spec` proves it from
a finite check when both pairs of automata are in state 0 exactly on blank
half-tapes and the marking of `B` looks only at whether each side is blank.
-/

namespace Utmost

namespace Descent

variable {m n : Nat} [NeZero n]

/-- The count at a configuration: `g` at its class. -/
def value (B : Mitm) (g : Nat → Nat → Nat → Nat → Nat) (q : Fin m) (t : Tape n) : Nat :=
  g (B.classL t.left) q.val t.head.val (B.classR t.right)

/-- The count at a configuration; halted ones are never compared and get `0`. -/
def configValue (B : Mitm) (g : Nat → Nat → Nat → Nat → Nat) : Config m n → Nat
  | .halted _ => 0
  | .running q t => value B g q t

/-- From a marked class the count has to fall, from any other not to rise. -/
def falls : Bool → Nat → Nat → Bool
  | true, src, tgt => Nat.ble (tgt + 1) src
  | false, src, tgt => Nat.ble tgt src

theorem falls_spec {marked : Bool} {src tgt : Nat} (h : falls marked src tgt = true) :
    tgt ≤ src ∧ (marked = true → tgt < src) := by
  cases marked with
  | true =>
    have h' : tgt + 1 ≤ src := Nat.le_of_ble_eq_true h
    exact ⟨Nat.le_of_lt h', fun _ => h'⟩
  | false =>
    have h' : tgt ≤ src := Nat.le_of_ble_eq_true h
    exact ⟨h', fun hf => absurd hf Bool.false_ne_true⟩

/-- The count along every class transition that moves right. -/
def checkRight (B : Mitm) (g : Nat → Nat → Nat → Nat → Nat) (M : TM m n) : Bool :=
  allFin B.kL fun a => allFin m fun q => allFin n fun s =>
  allFin B.kR fun b' => allFin n fun x =>
    match M.trans q s with
    | .halt => true
    | .step w .R q' =>
      falls (B.nonhalt a.val q.val s.val (B.dR b'.val x.val))
        (g a.val q.val s.val (B.dR b'.val x.val)) (g (B.dL a.val w.val) q'.val x.val b'.val)
    | .step _ .L _ => true

/-- The count along every class transition that moves left. -/
def checkLeft (B : Mitm) (g : Nat → Nat → Nat → Nat → Nat) (M : TM m n) : Bool :=
  allFin B.kL fun a' => allFin n fun x => allFin m fun q => allFin n fun s =>
  allFin B.kR fun b =>
    match M.trans q s with
    | .halt => true
    | .step w .L q' =>
      falls (B.nonhalt (B.dL a'.val x.val) q.val s.val b.val)
        (g (B.dL a'.val x.val) q.val s.val b.val) (g a'.val q'.val x.val (B.dR b.val w.val))
    | .step _ .R _ => true

/-- `g` does not rise along a step and falls from every marked class. -/
def check (B : Mitm) (g : Nat → Nat → Nat → Nat → Nat) (M : TM m n) : Bool :=
  B.wellFormed n && checkRight B g M && checkLeft B g M

/-- Every left half-tape is a cell on top of a half-tape, as far as its class
    and a move onto it can tell. -/
theorem left_decomp (B : Mitm) (h0 : B.dL 0 0 = 0) (l : List (Fin n)) :
    ∃ (x : Fin n) (ls : List (Fin n)),
      B.classL l = B.dL (B.classL ls) x.val ∧
        ∀ (s : Fin n) (r : List (Fin n)),
          Tape.moveLeft { left := l, head := s, right := r } =
            { left := ls, head := x, right := s :: r } := by
  cases l with
  | nil => exact ⟨blank n, [], h0.symm, fun _ _ => rfl⟩
  | cons x ls => exact ⟨x, ls, rfl, fun _ _ => rfl⟩

/-- The same on the right. -/
theorem right_decomp (B : Mitm) (h0 : B.dR 0 0 = 0) (r : List (Fin n)) :
    ∃ (x : Fin n) (rs : List (Fin n)),
      B.classR r = B.dR (B.classR rs) x.val ∧
        ∀ (l : List (Fin n)) (s : Fin n),
          Tape.moveRight { left := l, head := s, right := r } =
            { left := s :: l, head := x, right := rs } := by
  cases r with
  | nil => exact ⟨blank n, [], h0.symm, fun _ _ => rfl⟩
  | cons x rs => exact ⟨x, rs, rfl, fun _ _ => rfl⟩

/-- What the check says about one step between running configurations. -/
theorem step_le (B : Mitm) (g : Nat → Nat → Nat → Nat → Nat) (M : TM m n)
    (hB : check B g M = true) (q : Fin m) (t : Tape n) (q' : Fin m) (t' : Tape n)
    (hs : step M (.running q t) = .running q' t') :
    value B g q' t' ≤ value B g q t ∧ (B.inN q t = true → value B g q' t' < value B g q t) := by
  simp only [check, Bool.and_eq_true] at hB
  obtain ⟨⟨hwf, hR⟩, hL⟩ := hB
  obtain ⟨hkL, hkR, hdL, hdR, hL0, hR0⟩ := Mitm.wellFormed_spec B n hwf
  obtain ⟨xr, rs, hcr, hmr⟩ := right_decomp B hR0 t.right
  obtain ⟨xl, ls, hcl, hml⟩ := left_decomp B hL0 t.left
  cases htr : M.trans q t.head with
  | halt =>
    have hh : step M (.running q t) = .halted t := by simp only [step, htr]
    rw [hh] at hs
    cases hs
  | step w d q₁ =>
    cases d with
    | R =>
      have hh : step M (.running q t) =
          .running q₁ { left := w :: t.left, head := xr, right := rs } := by
        simp only [step, htr, Tape.move]
        rw [hmr]
      rw [hh] at hs
      injection hs with hq ht
      subst hq
      subst ht
      simp only [checkRight, allFin_eq_true_iff] at hR
      have hc := hR ⟨B.classL t.left, Mitm.classL_lt B hkL hdL _⟩ q t.head
        ⟨B.classR rs, Mitm.classR_lt B hkR hdR _⟩ xr
      rw [htr] at hc
      have hf : falls (B.nonhalt (B.classL t.left) q.val t.head.val (B.dR (B.classR rs) xr.val))
          (g (B.classL t.left) q.val t.head.val (B.dR (B.classR rs) xr.val))
          (g (B.dL (B.classL t.left) w.val) q₁.val xr.val (B.classR rs)) = true := hc
      rw [← hcr] at hf
      exact falls_spec hf
    | L =>
      have hh : step M (.running q t) =
          .running q₁ { left := ls, head := xl, right := w :: t.right } := by
        simp only [step, htr, Tape.move]
        rw [hml]
      rw [hh] at hs
      injection hs with hq ht
      subst hq
      subst ht
      simp only [checkLeft, allFin_eq_true_iff] at hL
      have hc := hL ⟨B.classL ls, Mitm.classL_lt B hkL hdL _⟩ xl q t.head
        ⟨B.classR t.right, Mitm.classR_lt B hkR hdR _⟩
      rw [htr] at hc
      have hf : falls (B.nonhalt (B.dL (B.classL ls) xl.val) q.val t.head.val (B.classR t.right))
          (g (B.dL (B.classL ls) xl.val) q.val t.head.val (B.classR t.right))
          (g (B.classL ls) q₁.val xl.val (B.dR (B.classR t.right) w.val)) = true := hc
      rw [← hcl] at hf
      exact falls_spec hf

/-- The count does not rise along a step. -/
theorem step_configValue_le {B : Mitm} {g : Nat → Nat → Nat → Nat → Nat} {M : TM m n}
    (hB : check B g M = true) (c : Config m n) :
    configValue B g (step M c) ≤ configValue B g c := by
  cases c with
  | halted t => exact Nat.le_refl _
  | running q t =>
    cases hs : step M (.running q t) with
    | halted t' => exact Nat.zero_le _
    | running q' t' => exact (step_le B g M hB q t q' t' hs).1

/-- The count does not rise along a run. -/
theorem run_configValue_le {B : Mitm} {g : Nat → Nat → Nat → Nat → Nat} {M : TM m n}
    (hB : check B g M = true) (k : Nat) (c : Config m n) :
    configValue B g (run M k c) ≤ configValue B g c := by
  induction k generalizing c with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (ih (step M c)) (step_configValue_le hB c)

/-- A running configuration in a marked class of `B`. -/
def atMarked (B : Mitm) : Config m n → Bool
  | .halted _ => false
  | .running q t => B.inN q t

/-- If every run reaches `stop` or a marked class of `B`, and the count falls
    at the marked classes and rises nowhere, every run reaches `stop`. -/
theorem reaches_of_descent {B : Mitm} {g : Nat → Nat → Nat → Nat → Nat} {M : TM m n}
    (hB : check B g M = true) (stop : Config m n → Bool) (hhalt : ∀ t, stop (.halted t) = true)
    (h : ∀ c, Rank.Reaches M (fun c => stop c || atMarked B c) c)
    (c : Config m n) : Rank.Reaches M stop c := by
  have key : ∀ (N : Nat) (c : Config m n), configValue B g c < N → Rank.Reaches M stop c := by
    intro N
    induction N with
    | zero =>
      intro c hc
      exact absurd hc (Nat.not_lt_zero _)
    | succ N ih =>
      intro c hc
      obtain ⟨k, hk⟩ := h c
      have hk' : (stop (run M k c) || atMarked B (run M k c)) = true := hk
      cases hstop : stop (run M k c) with
      | true => exact ⟨k, hstop⟩
      | false =>
        rw [hstop, Bool.false_or] at hk'
        have hle := run_configValue_le (M := M) hB k c
        cases hc' : run M k c with
        | halted t =>
          rw [hc'] at hk'
          exact absurd hk' Bool.false_ne_true
        | running q t =>
          rw [hc'] at hk' hle
          have hin : B.inN q t = true := hk'
          have hle' : value B g q t ≤ configValue B g c := hle
          cases hs : step M (.running q t) with
          | halted t' =>
            refine ⟨k + 1, ?_⟩
            rw [run_add, hc']
            show stop (step M (.running q t)) = true
            rw [hs]
            exact hhalt t'
          | running q' t' =>
            have hlt := (step_le B g M hB q t q' t' hs).2 hin
            have hlow : configValue B g (.running q' t' : Config m n) < N := by
              show value B g q' t' < N
              omega
            obtain ⟨j, hj⟩ := ih _ hlow
            refine ⟨k + (j + 1), ?_⟩
            rw [run_add, hc']
            show stop (run M j (step M (.running q t))) = true
            rw [hs]
            exact hj
  exact key (configValue B g c + 1) c (Nat.lt_succ_self _)

/-- A rank that falls outside a closed set `A` and a set `E`, and a count over
    automata `B` that falls at the marked classes of `B` and rises nowhere:
    if every configuration of `E` outside `A` lies in a marked class of `B`,
    every run halts or enters `A`. -/
theorem reaches_of_rank_descent {A B : Mitm} {E : Nat → Nat → Nat → Nat → Bool}
    {levels : List Level} {g : Nat → Nat → Nat → Nat → Nat} {M : TM m n}
    (hA : A.check M = true) (hR : Rank.check (A.exempt E) levels M = true)
    (hB : check B g M = true)
    (hEB : ∀ (q : Fin m) (t : Tape n),
      (A.mark E).inN q t = true → A.inN q t = false → B.inN q t = true)
    (c : Config m n) : Rank.Reaches M (Rank.settled A) c := by
  have hwf : (A.exempt E).wellFormed n = true := by
    simp only [Mitm.check, Bool.and_eq_true] at hA
    exact hA.1.1
  refine reaches_of_descent hB (Rank.settled A) (fun _ => rfl) ?_ c
  intro c
  refine Rank.reaches_of_exempt hwf hR (fun c => Rank.settled A c || atMarked B c)
    (fun _ => rfl) ?_ c
  intro q t hin
  refine ⟨0, ?_⟩
  show (A.inN q t || B.inN q t) = true
  rw [Mitm.exempt_inN] at hin
  cases hN : A.inN q t with
  | true => rfl
  | false =>
    rw [hN, Bool.false_or] at hin
    rw [hEB q t hin hN]
    rfl

/-! ## Where the two sets of automata meet -/

/-- A half-tape of blanks. -/
def allBlank : List (Fin n) → Bool
  | [] => true
  | x :: xs => allBlank xs && Nat.beq x.val 0

/-- Both side automata are in state 0 on blank half-tapes and nowhere else. -/
def zeroIsBlank (B : Mitm) (n : Nat) : Bool :=
  (allFin B.kL fun a => allFin n fun x =>
    Nat.beq (B.dL a.val x.val) 0 == (Nat.beq a.val 0 && Nat.beq x.val 0)) &&
  (allFin B.kR fun b => allFin n fun x =>
    Nat.beq (B.dR b.val x.val) 0 == (Nat.beq b.val 0 && Nat.beq x.val 0))

omit [NeZero n] in
theorem classL_zero {B : Mitm} (hwf : B.wellFormed n = true) (hz : zeroIsBlank B n = true)
    (l : List (Fin n)) : Nat.beq (B.classL l) 0 = allBlank l := by
  obtain ⟨hkL, _, hdL, _, _, _⟩ := Mitm.wellFormed_spec B n hwf
  simp only [zeroIsBlank, Bool.and_eq_true, allFin_eq_true_iff] at hz
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have h := eq_of_beq (hz.1 ⟨B.classL xs, Mitm.classL_lt B hkL hdL xs⟩ x)
    show Nat.beq (B.dL (B.classL xs) x.val) 0 = (allBlank xs && Nat.beq x.val 0)
    rw [← ih]
    exact h

omit [NeZero n] in
theorem classR_zero {B : Mitm} (hwf : B.wellFormed n = true) (hz : zeroIsBlank B n = true)
    (r : List (Fin n)) : Nat.beq (B.classR r) 0 = allBlank r := by
  obtain ⟨_, hkR, _, hdR, _, _⟩ := Mitm.wellFormed_spec B n hwf
  simp only [zeroIsBlank, Bool.and_eq_true, allFin_eq_true_iff] at hz
  induction r with
  | nil => rfl
  | cons x xs ih =>
    have h := eq_of_beq (hz.2 ⟨B.classR xs, Mitm.classR_lt B hkR hdR xs⟩ x)
    show Nat.beq (B.dR (B.classR xs) x.val) 0 = (allBlank xs && Nat.beq x.val 0)
    rw [← ih]
    exact h

/-- Every exempt class of `A` outside its closed set satisfies `f`, a marking
    that looks only at whether each half-tape is blank. -/
def bridge (A : Mitm) (E : Nat → Nat → Nat → Nat → Bool) (f : Bool → Nat → Nat → Bool → Bool)
    (m n : Nat) : Bool :=
  allFin A.kL fun a => allFin m fun q => allFin n fun s => allFin A.kR fun b =>
    !E a.val q.val s.val b.val || A.nonhalt a.val q.val s.val b.val ||
      f (Nat.beq a.val 0) q.val s.val (Nat.beq b.val 0)

omit [NeZero n] in
/-- The hypothesis `hEB` of `reaches_of_rank_descent`, from finite checks. -/
theorem bridge_spec {A B : Mitm} {E : Nat → Nat → Nat → Nat → Bool}
    {f : Bool → Nat → Nat → Bool → Bool}
    (hAwf : A.wellFormed n = true) (hBwf : B.wellFormed n = true)
    (hAz : zeroIsBlank A n = true) (hBz : zeroIsBlank B n = true)
    (hBm : ∀ a q s b, B.nonhalt a q s b = f (Nat.beq a 0) q s (Nat.beq b 0))
    (hbr : bridge A E f m n = true) (q : Fin m) (t : Tape n)
    (hE : (A.mark E).inN q t = true) (hN : A.inN q t = false) : B.inN q t = true := by
  obtain ⟨hkL, hkR, hdL, hdR, _, _⟩ := Mitm.wellFormed_spec A n hAwf
  simp only [bridge, allFin_eq_true_iff] at hbr
  have hc := hbr ⟨A.classL t.left, Mitm.classL_lt A hkL hdL _⟩ q t.head
    ⟨A.classR t.right, Mitm.classR_lt A hkR hdR _⟩
  rw [Mitm.mark_inN] at hE
  have hN' : A.nonhalt (A.classL t.left) q.val t.head.val (A.classR t.right) = false := hN
  have hc' : (!E (A.classL t.left) q.val t.head.val (A.classR t.right) ||
      A.nonhalt (A.classL t.left) q.val t.head.val (A.classR t.right) ||
      f (Nat.beq (A.classL t.left) 0) q.val t.head.val (Nat.beq (A.classR t.right) 0)) = true := hc
  rw [hE, hN'] at hc'
  have hf : f (Nat.beq (A.classL t.left) 0) q.val t.head.val (Nat.beq (A.classR t.right) 0)
      = true := hc'
  show B.nonhalt (B.classL t.left) q.val t.head.val (B.classR t.right) = true
  rw [hBm, classL_zero hBwf hBz, classR_zero hBwf hBz,
    ← classL_zero hAwf hAz, ← classR_zero hAwf hAz]
  exact hf

end Descent

/-- A checked closed set `A`, a rank that falls outside `A` and a set `E`, and
    a count that falls at the marked classes of `B`, which hold every
    configuration of `E` outside `A`, decide the machine. The decider is the
    one of `machineDecidedBy_of_rank`: simulation until the machine halts or
    enters the closed set. -/
theorem machineDecidedBy_of_rank_descent {m n : Nat} [NeZero n] {A B : Mitm}
    {E : Nat → Nat → Nat → Nat → Bool} {levels : List Level}
    {g : Nat → Nat → Nat → Nat → Nat} {M : TM m n}
    (hA : A.check M = true) (hR : Rank.check (A.exempt E) levels M = true)
    (hB : Descent.check B g M = true)
    (hEB : ∀ (q : Fin m) (t : Tape n),
      (A.mark E).inN q t = true → A.inN q t = false → B.inN q t = true) :
    MachineDecidedBy M
      (Rank.decideOfReaches A M (Descent.reaches_of_rank_descent hA hR hB hEB)) :=
  machineDecidedBy_of_reaches hA _

end Utmost
