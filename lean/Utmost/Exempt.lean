import Utmost.Rank
import Utmost.Sweep
import Utmost.Blanks

/-!
# Three-part certificates: a closed set, an exempt set, and a rank outside both

`machineDecidedBy_of_rank` decides a machine from a closed regular set `N` of
configurations that never halt and a rank that falls at every step outside
`N`. For some machines no such rank exists, whatever `N` is. The (4,2) machine
`---0LB_1RB1RC_1LA0RD_1LA1RD` goes from `B:[0]0 1ⁿ` on a blank tape to
`B:[0]0 1^((3n+3)/2)` when `n` is odd and halts when `n` is even, so it always
halts, after as many rounds as 2 divides `n + 3`; each round moves one cell
into the blank half-tape and uses up nothing. A tuple of weighted-automaton
values cannot fall along chains of that shape
(`decidability/targets/4x2-open.md`, section 6).

The certificate here has a third part: a set `E` of configurations whose runs
halt or enter `N`, proved by an argument of its own. The rank then has to fall
only at steps between configurations outside both `N` and `E`. The decider
does not change. It simulates until the machine halts or enters `N`, and that
ends because outside `N` and `E` the rank falls, and from `E` the run gets
there by the separate argument.

- `Rank.reaches_of_exempt` is the general statement. A rank over any
  well-formed `Mitm` whose marked classes are *exempt*, with a proof that
  every exempt configuration reaches a stopping condition, shows that every
  configuration reaches it. Nothing is asked of the exempt set but that.
- `Rank.reaches_of_check_exempt` is the three-part certificate: the exempt
  classes are those of a closed set `A` together with a second marked set `E`
  over the same side automata (`A.exempt E`), and every configuration of `E`
  halts or enters `A`. `Rank.reaches_of_check_halting` is the case where
  every configuration of `E` halts.
- `Rank.decideOfReaches` is the decider, simulation until the machine halts
  or enters the closed set, for any proof that this always happens, and
  `machineDecidedBy_of_reaches` its correctness.
- `machineDecidedBy_of_rank_exempt` and `machineDecidedBy_of_rank_halting`
  put them together.

`E` is a second marking of the classes of `A` so that the rank check stays a
boolean. What becomes of its configurations is a hypothesis each machine
supplies.
-/

namespace Utmost

namespace Mitm

/-- The side automata of `A` with another marked set. `(A.mark H).inN q t` says
    that the configuration `(q, t)` lies in a class marked by `H`. -/
def mark (A : Mitm) (H : Nat → Nat → Nat → Nat → Bool) : Mitm :=
  { A with nonhalt := H }

/-- `A` with the classes marked by `H` marked as well: the classes a rank is
    excused from when `A` is a closed set and `H` a set whose configurations
    are known to halt or enter it. -/
def exempt (A : Mitm) (H : Nat → Nat → Nat → Nat → Bool) : Mitm :=
  { A with nonhalt := fun a q s b => A.nonhalt a q s b || H a q s b }

/-- A marked set read from one natural number, bit
    `((a·m + q)·n + s)·kR + b`, as `Mitm.ofTables` reads its own. This is the
    shape `utmost rank --exempt` emits. -/
def marksOfBits (m n kR bits : Nat) : Nat → Nat → Nat → Nat → Bool :=
  fun a q s b => bits.testBit (((a * m + q) * n + s) * kR + b)

/-- The class of a left half-tape depends on the left automaton alone. -/
theorem classL_congr {n : Nat} {A B : Mitm} (h : A.dL = B.dL) (l : List (Fin n)) :
    A.classL l = B.classL l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show A.dL (A.classL xs) x.val = B.dL (B.classL xs) x.val
    rw [ih, h]

/-- The class of a right half-tape depends on the right automaton alone. -/
theorem classR_congr {n : Nat} {A B : Mitm} (h : A.dR = B.dR) (r : List (Fin n)) :
    A.classR r = B.classR r := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    show A.dR (A.classR xs) x.val = B.dR (B.classR xs) x.val
    rw [ih, h]

/-- Membership in a class of `H`, in terms of the classes `A` gives. -/
theorem mark_inN {m n : Nat} (A : Mitm) (H : Nat → Nat → Nat → Nat → Bool)
    (q : Fin m) (t : Tape n) :
    (A.mark H).inN q t = H (A.classL t.left) q.val t.head.val (A.classR t.right) := by
  show H ((A.mark H).classL t.left) q.val t.head.val ((A.mark H).classR t.right) = _
  rw [classL_congr (A := A.mark H) (B := A) rfl, classR_congr (A := A.mark H) (B := A) rfl]

theorem exempt_inN {m n : Nat} (A : Mitm) (H : Nat → Nat → Nat → Nat → Bool)
    (q : Fin m) (t : Tape n) :
    (A.exempt H).inN q t = (A.inN q t || (A.mark H).inN q t) := by
  rw [mark_inN]
  show (A.nonhalt ((A.exempt H).classL t.left) q.val t.head.val ((A.exempt H).classR t.right)
    || H ((A.exempt H).classL t.left) q.val t.head.val ((A.exempt H).classR t.right)) = _
  rw [classL_congr (A := A.exempt H) (B := A) rfl, classR_congr (A := A.exempt H) (B := A) rfl]
  rfl

/-- A set that passes its check is well formed. -/
theorem wellFormed_of_check {m n : Nat} [NeZero n] {A : Mitm} {M : TM m n}
    (h : A.check M = true) : A.wellFormed n = true := by
  simp only [Mitm.check, Bool.and_eq_true] at h
  exact h.1.1

/-- Blanks written out at the far end of a left half-tape do not change its
    class. -/
theorem classL_same {n : Nat} [NeZero n] (A : Mitm) (h0 : A.dL 0 0 = 0) :
    ∀ {l l' : List (Fin n)}, SameCells l l' → A.classL l = A.classL l'
  | [], [], _ => rfl
  | [], x :: xs, h => by
    have hx : blank n = x := h.headD
    have ih : A.classL ([] : List (Fin n)) = A.classL xs := classL_same A h0 h.tail
    show 0 = A.dL (A.classL xs) x.val
    rw [← ih, ← hx]
    exact h0.symm
  | x :: xs, [], h => by
    have hx : x = blank n := h.headD
    have ih : A.classL xs = A.classL ([] : List (Fin n)) := classL_same A h0 h.tail
    show A.dL (A.classL xs) x.val = 0
    rw [ih, hx]
    exact h0
  | x :: xs, y :: ys, h => by
    have hx : x = y := h.headD
    have ih : A.classL xs = A.classL ys := classL_same A h0 h.tail
    show A.dL (A.classL xs) x.val = A.dL (A.classL ys) y.val
    rw [ih, hx]

/-- The same on the right. -/
theorem classR_same {n : Nat} [NeZero n] (A : Mitm) (h0 : A.dR 0 0 = 0) :
    ∀ {r r' : List (Fin n)}, SameCells r r' → A.classR r = A.classR r'
  | [], [], _ => rfl
  | [], x :: xs, h => by
    have hx : blank n = x := h.headD
    have ih : A.classR ([] : List (Fin n)) = A.classR xs := classR_same A h0 h.tail
    show 0 = A.dR (A.classR xs) x.val
    rw [← ih, ← hx]
    exact h0.symm
  | x :: xs, [], h => by
    have hx : x = blank n := h.headD
    have ih : A.classR xs = A.classR ([] : List (Fin n)) := classR_same A h0 h.tail
    show A.dR (A.classR xs) x.val = 0
    rw [ih, hx]
    exact h0
  | x :: xs, y :: ys, h => by
    have hx : x = y := h.headD
    have ih : A.classR xs = A.classR ys := classR_same A h0 h.tail
    show A.dR (A.classR xs) x.val = A.dR (A.classR ys) y.val
    rw [ih, hx]

/-- Tapes that hold the same cells lie in the same class. -/
theorem inN_same {m n : Nat} [NeZero n] {A : Mitm} (hA : A.wellFormed n = true) (q : Fin m)
    {t t' : Tape n} (h : t.Same t') : A.inN q t = A.inN q t' := by
  obtain ⟨_, _, _, _, hL0, hR0⟩ := A.wellFormed_spec n hA
  show A.nonhalt (A.classL t.left) q.val t.head.val (A.classR t.right) =
    A.nonhalt (A.classL t'.left) q.val t'.head.val (A.classR t'.right)
  rw [classL_same A hL0 h.2.1, classR_same A hR0 h.2.2, h.1]

end Mitm

namespace Rank

variable {m n : Nat} [NeZero n]

/-- A rank that falls at every step between unmarked classes of `C` reduces
    "every configuration reaches `stop`" to the marked classes: if halted
    configurations are at `stop` and every configuration in a marked class
    reaches it, then every configuration does. `C` need not be closed. -/
theorem reaches_of_exempt {C : Mitm} {levels : List Level} {M : TM m n}
    (hC : C.wellFormed n = true) (hR : check C levels M = true)
    (stop : Config m n → Bool) (hhalt : ∀ t, stop (.halted t) = true)
    (hE : ∀ (q : Fin m) (t : Tape n), C.inN q t = true → Reaches M stop (.running q t))
    (c : Config m n) : Reaches M stop c := by
  refine (lexFalls_wf (configValue C) levels).induction
    (C := fun c : Config m n => Reaches M stop c) c ?_
  intro c ih
  cases c with
  | halted t => exact ⟨0, hhalt t⟩
  | running q t =>
    cases hin : C.inN q t with
    | true => exact hE q t hin
    | false =>
      cases step_falls C levels M hC hR q t hin with
      | inl hnext =>
        cases hs : step M (.running q t) with
        | halted t' =>
          refine ⟨1, ?_⟩
          show stop (step M (.running q t)) = true
          rw [hs]
          exact hhalt t'
        | running q' t' =>
          rw [hs] at hnext
          obtain ⟨k, hk⟩ := hE q' t' hnext
          refine ⟨k + 1, ?_⟩
          show stop (run M k (step M (.running q t))) = true
          rw [hs]
          exact hk
      | inr hfall =>
        obtain ⟨k, hk⟩ := ih _ hfall
        exact ⟨k + 1, hk⟩

/-- A configuration that halts reaches the decider's stopping set. -/
theorem reaches_settled_of_halts (A : Mitm) (M : TM m n) (c : Config m n) (h : Halts M c) :
    Reaches M (settled A) c := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  cases hc : run M k c with
  | halted t => rfl
  | running q t =>
    rw [hc] at hk
    exact absurd hk Bool.false_ne_true

/-- A run that gets to a configuration that reaches `stop` reaches `stop`. -/
theorem reaches_of_reaches {M : TM m n} {stop : Config m n → Bool} {c c' : Config m n}
    (h : Utmost.Reaches M c c') (h' : Reaches M stop c') : Reaches M stop c := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, hb⟩ := h'
  exact ⟨a + b, by rw [run_add]; exact hb⟩

/-- Whether the decider stops does not depend on which blanks are written
    out. -/
theorem settled_same {A : Mitm} (hA : A.wellFormed n = true) {c c' : Config m n}
    (h : Config.Same c c') : settled A c = settled A c' := by
  cases c <;> cases c'
  · rfl
  · exact absurd h id
  · exact absurd h id
  · obtain ⟨rfl, ht⟩ := h
    exact Mitm.inN_same hA _ ht

/-- Configurations the machine cannot tell apart reach the stopping set of
    the decider together. -/
theorem reaches_settled_congr {A : Mitm} (hA : A.wellFormed n = true) (M : TM m n)
    {c c' : Config m n} (h : Config.Same c c') :
    Reaches M (settled A) c ↔ Reaches M (settled A) c' := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← settled_same hA (run_same M k h)]; exact hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [settled_same hA (run_same M k h)]; exact hk⟩

/-- The three-part certificate. `A` is a checked closed set, `E` marks more
    classes over the same side automata, the run from every configuration in a
    class of `E` halts or enters the closed set, and the rank falls at every
    step between classes outside both. Then every configuration halts or
    enters the closed set in finitely many steps. -/
theorem reaches_of_check_exempt {A : Mitm} {E : Nat → Nat → Nat → Nat → Bool}
    {levels : List Level} {M : TM m n}
    (hA : A.check M = true) (hR : check (A.exempt E) levels M = true)
    (hE : ∀ (q : Fin m) (t : Tape n), (A.mark E).inN q t = true →
      Reaches M (settled A) (.running q t))
    (c : Config m n) : Reaches M (settled A) c := by
  have hwf : (A.exempt E).wellFormed n = true := by
    simp only [Mitm.check, Bool.and_eq_true] at hA
    exact hA.1.1
  refine reaches_of_exempt hwf hR (settled A) (fun _ => rfl) ?_ c
  intro q t hin
  rw [Mitm.exempt_inN] at hin
  cases hN : A.inN q t with
  | true => exact ⟨0, hN⟩
  | false =>
    rw [hN, Bool.false_or] at hin
    exact hE q t hin

/-- The three-part certificate when every configuration of the third part
    halts. -/
theorem reaches_of_check_halting {A : Mitm} {H : Nat → Nat → Nat → Nat → Bool}
    {levels : List Level} {M : TM m n}
    (hA : A.check M = true) (hR : check (A.exempt H) levels M = true)
    (hH : ∀ (q : Fin m) (t : Tape n), (A.mark H).inN q t = true → HaltsFrom M q t)
    (c : Config m n) : Reaches M (settled A) c :=
  reaches_of_check_exempt hA hR (fun q t h => reaches_settled_of_halts A M _ (hH q t h)) c

/-- Decide halting of `M` from `(q, t)` by simulating until the machine halts
    or enters a marked class of `A`, and reporting which. The proof that this
    always happens is what makes the simulation total; it is not consulted
    while running. -/
def decideOfReaches (A : Mitm) (M : TM m n) (h : ∀ c, Reaches M (settled A) c)
    (q : Fin m) (t : Tape n) : Bool :=
  (runUntil M (settled A) (.running q t) (h _)).isHalted

end Rank

/-- A configuration that halts still halts after any number of steps. -/
theorem halts_of_halts_run {m n : Nat} [NeZero n] (M : TM m n) (k : Nat) (c : Config m n)
    (h : Halts M c) : Halts M (run M k c) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, ?_⟩
  rw [← run_add, Nat.add_comm, run_add]
  cases hc : run M j c with
  | halted t => rw [run_halted]; rfl
  | running q t =>
    rw [hc] at hj
    exact absurd hj Bool.false_ne_true

/-- A checked closed set, and any proof that every run halts or enters it,
    decide the machine by simulation until one of the two happens. -/
theorem machineDecidedBy_of_reaches {m n : Nat} [NeZero n] {A : Mitm} {M : TM m n}
    (hA : A.check M = true) (h : ∀ c, Rank.Reaches M (Rank.settled A) c) :
    MachineDecidedBy M (Rank.decideOfReaches A M h) := by
  intro q t
  show (Rank.runUntil M (Rank.settled A) (.running q t) (h _)).isHalted = true ↔ HaltsFrom M q t
  obtain ⟨hstop, k, hk⟩ := Rank.runUntil_spec M (Rank.settled A) (.running q t) (h _)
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
      exact absurd hrun (A.not_halts_of_check M hA q' t' hstop)

/-- How the three parts assemble: a checked closed set `A`, a set `E` of
    configurations each of which halts or enters `A`, and a rank that passes
    its check with the classes of both exempted, decide the machine. The
    decider is the one of `machineDecidedBy_of_rank`: simulation until the
    machine halts or enters the closed set. -/
theorem machineDecidedBy_of_rank_exempt {m n : Nat} [NeZero n] {A : Mitm}
    {E : Nat → Nat → Nat → Nat → Bool} {levels : List Level} {M : TM m n}
    (hA : A.check M = true) (hR : Rank.check (A.exempt E) levels M = true)
    (hE : ∀ (q : Fin m) (t : Tape n), (A.mark E).inN q t = true →
      Rank.Reaches M (Rank.settled A) (.running q t)) :
    MachineDecidedBy M
      (Rank.decideOfReaches A M (Rank.reaches_of_check_exempt hA hR hE)) :=
  machineDecidedBy_of_reaches hA _

/-- The same when every configuration of the third part halts. -/
theorem machineDecidedBy_of_rank_halting {m n : Nat} [NeZero n] {A : Mitm}
    {H : Nat → Nat → Nat → Nat → Bool} {levels : List Level} {M : TM m n}
    (hA : A.check M = true) (hR : Rank.check (A.exempt H) levels M = true)
    (hH : ∀ (q : Fin m) (t : Tape n), (A.mark H).inN q t = true → HaltsFrom M q t) :
    MachineDecidedBy M
      (Rank.decideOfReaches A M (Rank.reaches_of_check_halting hA hR hH)) :=
  machineDecidedBy_of_reaches hA _

end Utmost
