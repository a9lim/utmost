import Utmost.Exempt

/-!
# Closed sets given by a predicate, and closed sets that look one way

`machineDecidedBy_of_reaches` (`Utmost/Exempt.lean`) decides a machine from a
checked closed set, given as a pair of side automata, and a proof that every
run halts or enters it. This file is the same step for a closed set given as
any Boolean predicate, with a proof that nothing in it halts
(`machineDecidedBy_of_stop`), and one tool for proving that every run halts
or enters such a set.

The tool is for a set that does not look at the cells right of the head: a
head that runs off to the left for ever, whatever it leaves behind, is the
usual case. For such a set, cells that the head has not reached yet on the
right can be dealt with one at a time. The run on a tape and the run on the
same tape with more cells beyond its right end agree until the head first
steps onto one of those cells. So if the run on the shorter tape halts or
enters the set, the run on the longer tape does the same, or its head steps
onto the first of the extra cells with one cell fewer still unread
(`reaches_append`). By induction on the cells right of the head, what has to
be proved is the case of a blank right half-tape (`reaches_of_blank_right`).
`reaches_prepend` and `reaches_of_blank_left` are the mirror images, for a
set that does not look left of the head.
-/

namespace Utmost

variable {m n : Nat} [NeZero n]

/-- Where a simulation stops: a halted configuration, or a running one in
    `N`. -/
def stopAt (N : Fin m → Tape n → Bool) : Config m n → Bool
  | .halted _ => true
  | .running q t => N q t

/-- A configuration that halts reaches the stopping set. -/
theorem reaches_stop_of_halts (N : Fin m → Tape n → Bool) (M : TM m n) (c : Config m n)
    (h : Halts M c) : Rank.Reaches M (stopAt N) c := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  cases hc : run M k c with
  | halted t => rfl
  | running q t =>
    rw [hc] at hk
    exact absurd hk Bool.false_ne_true

/-- Decide halting of `M` from `(q, t)` by simulating until the machine halts
    or enters `N`, and reporting which. The proof that this always happens is
    what makes the simulation total; it is not consulted while running. -/
def decideByStop (M : TM m n) (N : Fin m → Tape n → Bool)
    (h : ∀ c, Rank.Reaches M (stopAt N) c) (q : Fin m) (t : Tape n) : Bool :=
  (Rank.runUntil M (stopAt N) (.running q t) (h _)).isHalted

/-- A set of running configurations none of which halts, and any proof that
    every run halts or enters it, decide the machine by simulation until one
    of the two happens. -/
theorem machineDecidedBy_of_stop {M : TM m n} {N : Fin m → Tape n → Bool}
    (hN : ∀ q t, N q t = true → ¬ HaltsFrom M q t)
    (h : ∀ c, Rank.Reaches M (stopAt N) c) :
    MachineDecidedBy M (decideByStop M N h) := by
  intro q t
  show (Rank.runUntil M (stopAt N) (.running q t) (h _)).isHalted = true ↔ HaltsFrom M q t
  obtain ⟨hstop, k, hk⟩ := Rank.runUntil_spec M (stopAt N) (.running q t) (h _)
  rw [hk] at hstop ⊢
  constructor
  · intro hh
    exact ⟨k, hh⟩
  · intro hh
    cases hc : run M k (.running q t) with
    | halted t' => rfl
    | running q' t' =>
      rw [hc] at hstop
      have hrun : Halts M (.running q' t') := hc ▸ halts_of_halts_run M k _ hh
      exact absurd hrun (hN q' t' hstop)

/-- `N` does not look at the cells right of the head. -/
def LeftOnly (N : Fin m → Tape n → Bool) : Prop :=
  ∀ (q : Fin m) (l : List (Fin n)) (a : Fin n) (r r' : List (Fin n)),
    N q ⟨l, a, r⟩ = N q ⟨l, a, r'⟩

/-- More cells beyond the right end of a tape. If the run on the tape without
    them halts or enters a set that does not look right of the head, then so
    does the run on the tape with them, provided every configuration does in
    which the head has just stepped onto the first of them. Only the states
    that a move to the right enters come into it. -/
theorem reaches_append {M : TM m n} {N : Fin m → Tape n → Bool} (hN : LeftOnly N)
    (x : Fin n) (g : List (Fin n))
    (hg : ∀ (q : Fin m) (a w : Fin n) (q' : Fin m), M.trans q a = .step w .R q' →
      ∀ l, Rank.Reaches M (stopAt N) (.running q' ⟨l, x, g⟩)) :
    ∀ (k : Nat) (q : Fin m) (l : List (Fin n)) (a : Fin n) (r : List (Fin n)),
      stopAt N (run M k (.running q ⟨l, a, r⟩)) = true →
      Rank.Reaches M (stopAt N) (.running q ⟨l, a, r ++ x :: g⟩)
  | 0, q, l, a, r, h => by
    refine ⟨0, ?_⟩
    show N q ⟨l, a, r ++ x :: g⟩ = true
    rw [hN q l a _ r]
    exact h
  | k + 1, q, l, a, r, h => by
    have hs : run M (k + 1) (.running q ⟨l, a, r⟩) = run M k (step M (.running q ⟨l, a, r⟩)) :=
      rfl
    rw [hs] at h
    cases hT : M.trans q a with
    | halt =>
      refine ⟨1, ?_⟩
      have e : step M (.running q ⟨l, a, r ++ x :: g⟩) = .halted ⟨l, a, r ++ x :: g⟩ := by
        simp [step, hT]
      show stopAt N (step M (.running q ⟨l, a, r ++ x :: g⟩)) = true
      rw [e]
      rfl
    | step w d q' =>
      cases d with
      | L =>
        cases l with
        | nil =>
          have e1 : step M (.running q ⟨[], a, r⟩) = .running q' ⟨[], blank n, w :: r⟩ := by
            simp [step, hT, Tape.move, Tape.moveLeft]
          have e2 : step M (.running q ⟨[], a, r ++ x :: g⟩) =
              .running q' ⟨[], blank n, (w :: r) ++ x :: g⟩ := by
            simp [step, hT, Tape.move, Tape.moveLeft]
          rw [e1] at h
          exact Rank.reaches_of_reaches (Reaches.of_step e2)
            (reaches_append hN x g hg k q' [] (blank n) (w :: r) h)
        | cons b l' =>
          have e1 : step M (.running q ⟨b :: l', a, r⟩) = .running q' ⟨l', b, w :: r⟩ := by
            simp [step, hT, Tape.move, Tape.moveLeft]
          have e2 : step M (.running q ⟨b :: l', a, r ++ x :: g⟩) =
              .running q' ⟨l', b, (w :: r) ++ x :: g⟩ := by
            simp [step, hT, Tape.move, Tape.moveLeft]
          rw [e1] at h
          exact Rank.reaches_of_reaches (Reaches.of_step e2)
            (reaches_append hN x g hg k q' l' b (w :: r) h)
      | R =>
        cases r with
        | nil =>
          have e2 : step M (.running q ⟨l, a, [] ++ x :: g⟩) = .running q' ⟨w :: l, x, g⟩ := by
            simp [step, hT, Tape.move, Tape.moveRight]
          exact Rank.reaches_of_reaches (Reaches.of_step e2) (hg q a w q' hT (w :: l))
        | cons b r' =>
          have e1 : step M (.running q ⟨l, a, b :: r'⟩) = .running q' ⟨w :: l, b, r'⟩ := by
            simp [step, hT, Tape.move, Tape.moveRight]
          have e2 : step M (.running q ⟨l, a, (b :: r') ++ x :: g⟩) =
              .running q' ⟨w :: l, b, r' ++ x :: g⟩ := by
            simp [step, hT, Tape.move, Tape.moveRight]
          rw [e1] at h
          exact Rank.reaches_of_reaches (Reaches.of_step e2)
            (reaches_append hN x g hg k q' (w :: l) b r' h)

/-- The induction on the cells right of the head: a set that does not look
    right of the head is reached or the machine halts from every
    configuration, if it is from every configuration with a blank right
    half-tape. -/
theorem reaches_of_blank_right {M : TM m n} {N : Fin m → Tape n → Bool} (hN : LeftOnly N)
    (h0 : ∀ (q : Fin m) (l : List (Fin n)) (a : Fin n),
      Rank.Reaches M (stopAt N) (.running q ⟨l, a, []⟩)) :
    ∀ (r : List (Fin n)) (q : Fin m) (l : List (Fin n)) (a : Fin n),
      Rank.Reaches M (stopAt N) (.running q ⟨l, a, r⟩)
  | [], q, l, a => h0 q l a
  | x :: g, q, l, a => by
    obtain ⟨k, hk⟩ := h0 q l a
    exact reaches_append hN x g (fun _ _ _ q' _ l' => reaches_of_blank_right hN h0 g q' l' x)
      k q l a [] hk

/-! ## The mirror image -/

/-- `N` does not look at the cells left of the head. -/
def RightOnly (N : Fin m → Tape n → Bool) : Prop :=
  ∀ (q : Fin m) (l l' : List (Fin n)) (a : Fin n) (r : List (Fin n)),
    N q ⟨l, a, r⟩ = N q ⟨l', a, r⟩

/-- More cells beyond the left end of a tape: `reaches_append` with the sides
    exchanged. Only the states that a move to the left enters come into it. -/
theorem reaches_prepend {M : TM m n} {N : Fin m → Tape n → Bool} (hN : RightOnly N)
    (x : Fin n) (g : List (Fin n))
    (hg : ∀ (q : Fin m) (a w : Fin n) (q' : Fin m), M.trans q a = .step w .L q' →
      ∀ r, Rank.Reaches M (stopAt N) (.running q' ⟨g, x, r⟩)) :
    ∀ (k : Nat) (q : Fin m) (l : List (Fin n)) (a : Fin n) (r : List (Fin n)),
      stopAt N (run M k (.running q ⟨l, a, r⟩)) = true →
      Rank.Reaches M (stopAt N) (.running q ⟨l ++ x :: g, a, r⟩)
  | 0, q, l, a, r, h => by
    refine ⟨0, ?_⟩
    show N q ⟨l ++ x :: g, a, r⟩ = true
    rw [hN q _ l a r]
    exact h
  | k + 1, q, l, a, r, h => by
    have hs : run M (k + 1) (.running q ⟨l, a, r⟩) = run M k (step M (.running q ⟨l, a, r⟩)) :=
      rfl
    rw [hs] at h
    cases hT : M.trans q a with
    | halt =>
      refine ⟨1, ?_⟩
      have e : step M (.running q ⟨l ++ x :: g, a, r⟩) = .halted ⟨l ++ x :: g, a, r⟩ := by
        simp [step, hT]
      show stopAt N (step M (.running q ⟨l ++ x :: g, a, r⟩)) = true
      rw [e]
      rfl
    | step w d q' =>
      cases d with
      | R =>
        cases r with
        | nil =>
          have e1 : step M (.running q ⟨l, a, []⟩) = .running q' ⟨w :: l, blank n, []⟩ := by
            simp [step, hT, Tape.move, Tape.moveRight]
          have e2 : step M (.running q ⟨l ++ x :: g, a, []⟩) =
              .running q' ⟨(w :: l) ++ x :: g, blank n, []⟩ := by
            simp [step, hT, Tape.move, Tape.moveRight]
          rw [e1] at h
          exact Rank.reaches_of_reaches (Reaches.of_step e2)
            (reaches_prepend hN x g hg k q' (w :: l) (blank n) [] h)
        | cons b r' =>
          have e1 : step M (.running q ⟨l, a, b :: r'⟩) = .running q' ⟨w :: l, b, r'⟩ := by
            simp [step, hT, Tape.move, Tape.moveRight]
          have e2 : step M (.running q ⟨l ++ x :: g, a, b :: r'⟩) =
              .running q' ⟨(w :: l) ++ x :: g, b, r'⟩ := by
            simp [step, hT, Tape.move, Tape.moveRight]
          rw [e1] at h
          exact Rank.reaches_of_reaches (Reaches.of_step e2)
            (reaches_prepend hN x g hg k q' (w :: l) b r' h)
      | L =>
        cases l with
        | nil =>
          have e2 : step M (.running q ⟨[] ++ x :: g, a, r⟩) = .running q' ⟨g, x, w :: r⟩ := by
            simp [step, hT, Tape.move, Tape.moveLeft]
          exact Rank.reaches_of_reaches (Reaches.of_step e2) (hg q a w q' hT (w :: r))
        | cons b l' =>
          have e1 : step M (.running q ⟨b :: l', a, r⟩) = .running q' ⟨l', b, w :: r⟩ := by
            simp [step, hT, Tape.move, Tape.moveLeft]
          have e2 : step M (.running q ⟨(b :: l') ++ x :: g, a, r⟩) =
              .running q' ⟨l' ++ x :: g, b, w :: r⟩ := by
            simp [step, hT, Tape.move, Tape.moveLeft]
          rw [e1] at h
          exact Rank.reaches_of_reaches (Reaches.of_step e2)
            (reaches_prepend hN x g hg k q' l' b (w :: r) h)

/-- The induction on the cells left of the head. -/
theorem reaches_of_blank_left {M : TM m n} {N : Fin m → Tape n → Bool} (hN : RightOnly N)
    (h0 : ∀ (q : Fin m) (a : Fin n) (r : List (Fin n)),
      Rank.Reaches M (stopAt N) (.running q ⟨[], a, r⟩)) :
    ∀ (l : List (Fin n)) (q : Fin m) (a : Fin n) (r : List (Fin n)),
      Rank.Reaches M (stopAt N) (.running q ⟨l, a, r⟩)
  | [], q, a, r => h0 q a r
  | x :: g, q, a, r => by
    obtain ⟨k, hk⟩ := h0 q a r
    exact reaches_prepend hN x g (fun _ _ _ q' _ r' => reaches_of_blank_left hN h0 g q' x r')
      k q [] a r hk

end Utmost
