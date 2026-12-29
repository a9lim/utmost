import Utmost.Sweep

/-!
# Macro rules: symbolic configurations, checked by reflection

A hand proof of a hard machine has the same first layer every time: the run between two
visits of some kind is a rewrite on words, stated with the tails beyond the words left
abstract and proved by symbolic execution. This file checks such rewrites by computation.

A *symbolic configuration* (`SCfg`) is a state and two half-tapes, each a list of segments
(`Seg`: one cell, or a run `u^e` of a word `u` repeated `e` times, `e` an affine expression in
natural-number variables) followed by a tail that is either arbitrary (`free`) or all blanks.
Its denotation at variables `ν` and tails `tl`, `tr` is the configuration with the head on the
first cell of the right side (`Tape.atR`). The left side is stored nearest cell first, like
`Tape.left`, and so are the words of the runs on it.

A *rule* (`Rule`) says that from every instance of its left-hand side the machine reaches the
same instance of its right-hand side, with the same tails, or halts (`Rule.Holds`).
`checkRules` runs a certificate for each rule of a list through a symbolic executor and
compares the result with the claimed right-hand side; `checkRules_sound` says that every rule
of a list that passes holds. A certificate is a list of `Step`s: machine steps (the head's cell
must be explicit), reshaping of runs, applications of earlier rules at an instance, crossings
of a whole run by a rule that crosses one copy of its word (`iterR`, `iterL`), and, in a proof
by induction on a variable, applications of the rule itself at the variable's predecessor.

The certificates are found by `utmost macro` in the Rust crate and only replayed here, so the
kernel does one `decide` per list of rules. The text form, and what the rules are for, are in
`decidability/targets/4x2-macro.md` ("Rule format").
-/

namespace Utmost
namespace Macro

/-! ## Affine expressions -/

/-- `⟨c, a⟩` is `c + a[0]·x₀ + a[1]·x₁ + …`. Missing coefficients are 0. -/
structure Exp where
  c : Nat
  a : List Nat
  deriving Repr, Inhabited

namespace Exp

/-- `a[0]·ν 0 + a[1]·ν 1 + …`. -/
def dot : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | x :: xs, ν => x * ν 0 + dot xs (fun i => ν (i + 1))

def eval (e : Exp) (ν : Nat → Nat) : Nat := e.c + dot e.a ν

def const (k : Nat) : Exp := ⟨k, []⟩

/-- `1·xᵢ`. -/
def unit : Nat → List Nat
  | 0 => [1]
  | i + 1 => 0 :: unit i

def var (i : Nat) : Exp := ⟨0, unit i⟩

def addL : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: addL xs ys

def add (e f : Exp) : Exp := ⟨e.c + f.c, addL e.a f.a⟩

def scale (k : Nat) (e : Exp) : Exp := ⟨k * e.c, e.a.map (k * ·)⟩

def pred (e : Exp) : Exp := ⟨e.c - 1, e.a⟩

def succ (e : Exp) : Exp := ⟨e.c + 1, e.a⟩

def allZero : List Nat → Bool
  | [] => true
  | x :: xs => x == 0 && allZero xs

/-- Coefficient lists equal, missing entries read as 0. -/
def eqL : List Nat → List Nat → Bool
  | [], ys => allZero ys
  | x :: xs, [] => allZero (x :: xs)
  | x :: xs, y :: ys => x == y && eqL xs ys

def beq (e f : Exp) : Bool := e.c == f.c && eqL e.a f.a

/-- Element `i` of a list, if there is one. -/
def nth {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => nth xs i

/-- A substitution: variable `i` goes to entry `i`, and past the end of the list to itself. -/
def look (σ : List Exp) (i : Nat) : Exp :=
  match nth σ i with
  | some e => e
  | none => var i

def substA : List Nat → (Nat → Exp) → Exp
  | [], _ => const 0
  | x :: xs, f => add (scale x (f 0)) (substA xs (fun i => f (i + 1)))

def subst (e : Exp) (σ : List Exp) : Exp := add (const e.c) (substA e.a (look σ))

/-- The variables after a substitution. -/
def evalSub (σ : List Exp) (ν : Nat → Nat) : Nat → Nat := fun i => (look σ i).eval ν

theorem dot_nil (ν : Nat → Nat) : dot [] ν = 0 := rfl

theorem dot_addL : ∀ (a b : List Nat) (ν : Nat → Nat), dot (addL a b) ν = dot a ν + dot b ν
  | [], b, ν => by simp [addL, dot]
  | x :: xs, [], ν => by simp [addL, dot]
  | x :: xs, y :: ys, ν => by
    simp only [addL, dot]
    rw [dot_addL xs ys]
    rw [Nat.add_mul]
    omega

theorem dot_map : ∀ (k : Nat) (a : List Nat) (ν : Nat → Nat),
    dot (a.map (k * ·)) ν = k * dot a ν
  | k, [], ν => by simp [dot]
  | k, x :: xs, ν => by
    simp only [List.map, dot]
    rw [dot_map k xs, Nat.mul_add, Nat.mul_assoc]

theorem eval_add (e f : Exp) (ν : Nat → Nat) : (add e f).eval ν = e.eval ν + f.eval ν := by
  simp only [add, eval, dot_addL]
  omega

theorem eval_scale (k : Nat) (e : Exp) (ν : Nat → Nat) : (scale k e).eval ν = k * e.eval ν := by
  simp only [scale, eval, dot_map, Nat.mul_add]

theorem eval_const (k : Nat) (ν : Nat → Nat) : (const k).eval ν = k := by
  simp [const, eval, dot]

theorem dot_unit : ∀ (i : Nat) (ν : Nat → Nat), dot (unit i) ν = ν i
  | 0, ν => by simp [unit, dot]
  | i + 1, ν => by
    simp only [unit, dot, Nat.zero_mul, Nat.zero_add]
    exact dot_unit i (fun j => ν (j + 1))

theorem eval_var (i : Nat) (ν : Nat → Nat) : (var i).eval ν = ν i := by
  simp [var, eval, dot_unit]

theorem eval_pred {e : Exp} (h : 0 < e.c) (ν : Nat → Nat) : (pred e).eval ν + 1 = e.eval ν := by
  simp only [pred, eval]
  omega

theorem eval_succ (e : Exp) (ν : Nat → Nat) : (succ e).eval ν = e.eval ν + 1 := by
  simp only [succ, eval]
  omega

theorem dot_allZero : ∀ (a : List Nat) (ν : Nat → Nat), allZero a = true → dot a ν = 0
  | [], _, _ => rfl
  | x :: xs, ν, h => by
    simp only [allZero, Bool.and_eq_true, beq_iff_eq] at h
    simp only [dot, h.1, Nat.zero_mul, Nat.zero_add]
    exact dot_allZero xs _ h.2

theorem eval_allZero {e : Exp} (h0 : e.c = 0) (h : allZero e.a = true) (ν : Nat → Nat) :
    e.eval ν = 0 := by
  simp only [eval, h0, dot_allZero e.a ν h]

theorem dot_eqL : ∀ (a b : List Nat) (ν : Nat → Nat), eqL a b = true → dot a ν = dot b ν
  | [], ys, ν, h => by
    rw [dot_allZero ys ν h]
    rfl
  | x :: xs, [], ν, h => by
    rw [dot_allZero (x :: xs) ν h]
    rfl
  | x :: xs, y :: ys, ν, h => by
    simp only [eqL, Bool.and_eq_true, beq_iff_eq] at h
    simp only [dot, h.1]
    rw [dot_eqL xs ys _ h.2]

theorem eval_beq {e f : Exp} (h : beq e f = true) (ν : Nat → Nat) : e.eval ν = f.eval ν := by
  simp only [beq, Bool.and_eq_true, beq_iff_eq] at h
  simp only [eval, h.1, dot_eqL e.a f.a ν h.2]

theorem eval_substA : ∀ (a : List Nat) (f : Nat → Exp) (ν : Nat → Nat),
    (substA a f).eval ν = dot a (fun i => (f i).eval ν)
  | [], f, ν => by simp [substA, eval_const, dot]
  | x :: xs, f, ν => by
    simp only [substA, eval_add, eval_scale, dot]
    rw [eval_substA xs]

theorem eval_subst (e : Exp) (σ : List Exp) (ν : Nat → Nat) :
    (subst e σ).eval ν = e.eval (evalSub σ ν) := by
  rw [subst, eval_add, eval_const, eval_substA]
  rfl

theorem evalSub_nil (ν : Nat → Nat) : evalSub [] ν = ν := by
  funext i
  simp [evalSub, look, nth, eval_var]

end Exp

/-! ## Segments, sides and symbolic configurations -/

/-- `u` repeated `k` times. -/
def pow {α : Type} (u : List α) : Nat → List α
  | 0 => []
  | k + 1 => u ++ pow u k

theorem pow_nil {α : Type} : ∀ k : Nat, pow ([] : List α) k = []
  | 0 => rfl
  | k + 1 => by simp [pow, pow_nil k]

theorem pow_succ' {α : Type} (u : List α) : ∀ k : Nat, pow u (k + 1) = pow u k ++ u
  | 0 => by simp [pow]
  | k + 1 => by
    show u ++ pow u (k + 1) = (u ++ pow u k) ++ u
    rw [pow_succ' u k, List.append_assoc]

theorem pow_single {α : Type} (a : α) : ∀ k : Nat, pow [a] k = List.replicate k a
  | 0 => rfl
  | k + 1 => by simp [pow, pow_single a k, List.replicate_succ]

inductive Seg (n : Nat) where
  | cell (a : Fin n)
  | run (u : List (Fin n)) (e : Exp)
  deriving Repr

namespace Seg

variable {n : Nat}

def denote : Seg n → (Nat → Nat) → List (Fin n)
  | .cell a, _ => [a]
  | .run u e, ν => pow u (e.eval ν)

def subst (σ : List Exp) : Seg n → Seg n
  | .cell a => .cell a
  | .run u e => .run u (e.subst σ)

def wordBeq : List (Fin n) → List (Fin n) → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.val == y.val && wordBeq xs ys
  | _, _ => false

def beq : Seg n → Seg n → Bool
  | .cell a, .cell b => a.val == b.val
  | .run u e, .run v f => wordBeq u v && Exp.beq e f
  | _, _ => false

theorem eq_of_wordBeq : ∀ {u v : List (Fin n)}, wordBeq u v = true → u = v
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [wordBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [Fin.ext h.1, eq_of_wordBeq h.2]
  | [], _ :: _, h => by simp [wordBeq] at h
  | _ :: _, [], h => by simp [wordBeq] at h

theorem denote_beq {s t : Seg n} (h : beq s t = true) (ν : Nat → Nat) :
    s.denote ν = t.denote ν := by
  cases s with
  | cell a =>
    cases t with
    | cell b =>
      simp only [beq, beq_iff_eq] at h
      rw [Fin.ext h]
    | run v f => simp [beq] at h
  | run u e =>
    cases t with
    | cell b => simp [beq] at h
    | run v f =>
      simp only [beq, Bool.and_eq_true] at h
      simp only [denote, eq_of_wordBeq h.1, Exp.eval_beq h.2]

theorem denote_subst (σ : List Exp) (s : Seg n) (ν : Nat → Nat) :
    (s.subst σ).denote ν = s.denote (Exp.evalSub σ ν) := by
  cases s with
  | cell a => rfl
  | run u e => simp only [subst, denote, Exp.eval_subst]

end Seg

/-- The cells of a list of segments, in order. -/
def flat {n : Nat} : List (Seg n) → (Nat → Nat) → List (Fin n)
  | [], _ => []
  | s :: ss, ν => s.denote ν ++ flat ss ν

theorem flat_append {n : Nat} : ∀ (a b : List (Seg n)) (ν : Nat → Nat),
    flat (a ++ b) ν = flat a ν ++ flat b ν
  | [], b, ν => rfl
  | s :: ss, b, ν => by simp [flat, flat_append ss b ν, List.append_assoc]

theorem flat_cells {n : Nat} : ∀ (u : List (Fin n)) (ν : Nat → Nat),
    flat (u.map Seg.cell) ν = u
  | [], _ => rfl
  | x :: xs, ν => by simp [flat, Seg.denote, flat_cells xs ν]

/-- One half-tape: segments, then an arbitrary tail (`free`) or blanks. -/
structure Side (n : Nat) where
  segs : List (Seg n)
  free : Bool
  deriving Repr

/-- A state and two half-tapes, the head on the first cell of `R`; `L` nearest cell first. -/
structure SCfg (m n : Nat) where
  q : Fin m
  L : Side n
  R : Side n
  deriving Repr

def tailOf {n : Nat} (free : Bool) (t : List (Fin n)) : List (Fin n) := if free then t else []

def Side.denote {n : Nat} (s : Side n) (ν : Nat → Nat) (t : List (Fin n)) : List (Fin n) :=
  flat s.segs ν ++ tailOf s.free t

def SCfg.denote {m n : Nat} [NeZero n] (c : SCfg m n) (ν : Nat → Nat) (tl tr : List (Fin n)) :
    Config m n :=
  .running c.q (Tape.atR (c.L.denote ν tl) (c.R.denote ν tr))

def Side.subst {n : Nat} (σ : List Exp) (s : Side n) : Side n :=
  ⟨s.segs.map (Seg.subst σ), s.free⟩

def SCfg.subst {m n : Nat} (σ : List Exp) (c : SCfg m n) : SCfg m n :=
  ⟨c.q, c.L.subst σ, c.R.subst σ⟩

theorem flat_subst {n : Nat} (σ : List Exp) : ∀ (ss : List (Seg n)) (ν : Nat → Nat),
    flat (ss.map (Seg.subst σ)) ν = flat ss (Exp.evalSub σ ν)
  | [], _ => rfl
  | s :: ss, ν => by simp [flat, Seg.denote_subst, flat_subst σ ss ν]

theorem Side.denote_subst {n : Nat} (σ : List Exp) (s : Side n) (ν : Nat → Nat)
    (t : List (Fin n)) : (s.subst σ).denote ν t = s.denote (Exp.evalSub σ ν) t := by
  simp only [Side.subst, Side.denote, flat_subst]

theorem SCfg.denote_subst {m n : Nat} [NeZero n] (σ : List Exp) (c : SCfg m n)
    (ν : Nat → Nat) (tl tr : List (Fin n)) :
    (c.subst σ).denote ν tl tr = c.denote (Exp.evalSub σ ν) tl tr := by
  simp only [SCfg.subst, SCfg.denote, Side.denote_subst]

def segsBeq {n : Nat} : List (Seg n) → List (Seg n) → Bool
  | [], [] => true
  | s :: ss, t :: ts => Seg.beq s t && segsBeq ss ts
  | _, _ => false

theorem flat_beq {n : Nat} : ∀ {a b : List (Seg n)}, segsBeq a b = true → ∀ ν, flat a ν = flat b ν
  | [], [], _, _ => rfl
  | s :: ss, t :: ts, h, ν => by
    simp only [segsBeq, Bool.and_eq_true] at h
    simp only [flat, Seg.denote_beq h.1 ν, flat_beq h.2 ν]
  | [], _ :: _, h, _ => by simp [segsBeq] at h
  | _ :: _, [], h, _ => by simp [segsBeq] at h

def Side.beq {n : Nat} (s t : Side n) : Bool := segsBeq s.segs t.segs && s.free == t.free

def SCfg.beq {m n : Nat} (c d : SCfg m n) : Bool :=
  c.q.val == d.q.val && c.L.beq d.L && c.R.beq d.R

theorem Side.denote_beq {n : Nat} {s t : Side n} (h : s.beq t = true) (ν : Nat → Nat)
    (x : List (Fin n)) : s.denote ν x = t.denote ν x := by
  simp only [Side.beq, Bool.and_eq_true, beq_iff_eq] at h
  simp only [Side.denote, flat_beq h.1 ν, h.2]

theorem SCfg.denote_beq {m n : Nat} [NeZero n] {c d : SCfg m n} (h : c.beq d = true)
    (ν : Nat → Nat) (tl tr : List (Fin n)) : c.denote ν tl tr = d.denote ν tl tr := by
  simp only [SCfg.beq, Bool.and_eq_true, beq_iff_eq] at h
  simp only [SCfg.denote, Fin.ext h.1.1, Side.denote_beq h.1.2, Side.denote_beq h.2]

/-! ## Rules -/

/-- `lhs` reaches `rhs`, or halts if `rhs` is `none`. -/
structure Rule (m n : Nat) where
  lhs : SCfg m n
  rhs : Option (SCfg m n)
  deriving Repr

variable {m n : Nat} [NeZero n]

/-- What a run from `c0` does that a right-hand side claims: reach it, or halt for `none`. -/
def Outcome (M : TM m n) (c0 : Config m n) (ν : Nat → Nat) (tl tr : List (Fin n)) :
    Option (SCfg m n) → Prop
  | some d => Reaches M c0 (d.denote ν tl tr)
  | none => Halts M c0

/-- The rule at one value of its variables, for every pair of tails. -/
def Rule.InstHolds (M : TM m n) (r : Rule m n) (ν : Nat → Nat) : Prop :=
  ∀ tl tr : List (Fin n), Outcome M (r.lhs.denote ν tl tr) ν tl tr r.rhs

/-- The rule at every value of its variables. -/
def Rule.Holds (M : TM m n) (r : Rule m n) : Prop := ∀ ν, r.InstHolds M ν

/-! ## The executor -/

/-- The head's cell of a side and the side after it, if it is explicit: a cell, the first cell
    of a run whose exponent is at least 1, or a blank at a blank end. Runs that are empty for
    every value of the variables are passed over. -/
def headCell : List (Seg n) → Bool → Option (Fin n × List (Seg n))
  | [], free => if free then none else some (blank n, [])
  | .cell a :: rest, _ => some (a, rest)
  | .run [] _ :: rest, free => headCell rest free
  | .run (a :: u) e :: rest, free =>
    if 0 < e.c then some (a, u.map Seg.cell ++ .run (a :: u) e.pred :: rest)
    else if e.c == 0 && Exp.allZero e.a then headCell rest free else none

theorem headCell_spec : ∀ (ss : List (Seg n)) (free : Bool) (a : Fin n) (ss' : List (Seg n)),
    headCell ss free = some (a, ss') → ∀ (ν : Nat → Nat) (t : List (Fin n)),
    (flat ss ν ++ tailOf free t).headD (blank n) = a ∧
      (flat ss ν ++ tailOf free t).tail = flat ss' ν ++ tailOf free t
  | [], free, a, ss', h, ν, t => by
    cases free with
    | true => simp [headCell] at h
    | false =>
      simp only [headCell, if_false, Bool.false_eq_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [flat, tailOf]
  | .cell b :: rest, free, a, ss', h, ν, t => by
    simp only [headCell, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [flat, Seg.denote]
  | .run [] e :: rest, free, a, ss', h, ν, t => by
    simp only [headCell] at h
    have := headCell_spec rest free a ss' h ν t
    simpa [flat, Seg.denote, pow_nil] using this
  | .run (b :: u) e :: rest, free, a, ss', h, ν, t => by
    simp only [headCell] at h
    by_cases hc : 0 < e.c
    · simp only [hc, if_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have he := Exp.eval_pred hc ν
      simp [flat, Seg.denote, ← he, pow, flat_append, flat_cells, List.append_assoc]
    · simp only [hc, if_false] at h
      by_cases hz : (e.c == 0 && Exp.allZero e.a) = true
      · simp only [hz, if_true] at h
        have := headCell_spec rest free a ss' h ν t
        simp only [Bool.and_eq_true, beq_iff_eq] at hz
        simpa [flat, Seg.denote, Exp.eval_allZero hz.1 hz.2, pow] using this
      · simp only [hz, if_false, Bool.false_eq_true] at h
        exact absurd h (by simp)

/-- What one stretch of execution came to. -/
inductive Res (m n : Nat) where
  | run (c : SCfg m n)
  | halted
  | stuck

/-- The result is what the run from `c0` does, at variables `ν` and tails `tl`, `tr`. -/
def Res.Good (M : TM m n) (ν : Nat → Nat) (tl tr : List (Fin n)) (c0 : Config m n) :
    Res m n → Prop
  | .run c => Reaches M c0 (c.denote ν tl tr)
  | .halted => Halts M c0
  | .stuck => True

theorem Res.good_of_reaches {M : TM m n} {ν : Nat → Nat} {tl tr : List (Fin n)}
    {c0 c1 : Config m n} (h : Reaches M c0 c1) : ∀ {r : Res m n}, r.Good M ν tl tr c1 →
    r.Good M ν tl tr c0
  | .run _, h' => Reaches.trans h h'
  | .halted, h' => Reaches.halts_of h h'
  | .stuck, _ => trivial

/-- One machine step. -/
def micro (M : TM m n) (c : SCfg m n) : Res m n :=
  match headCell c.R.segs c.R.free with
  | none => .stuck
  | some (a, R') =>
    match M.trans c.q a with
    | .halt => .halted
    | .step w .R q' => .run ⟨q', ⟨.cell w :: c.L.segs, c.L.free⟩, ⟨R', c.R.free⟩⟩
    | .step w .L q' =>
      match headCell c.L.segs c.L.free with
      | none => .stuck
      | some (b, L') => .run ⟨q', ⟨L', c.L.free⟩, ⟨.cell b :: .cell w :: R', c.R.free⟩⟩

theorem micro_good (M : TM m n) (c : SCfg m n) (ν : Nat → Nat) (tl tr : List (Fin n)) :
    (micro M c).Good M ν tl tr (c.denote ν tl tr) := by
  unfold micro
  split
  · trivial
  · rename_i a R' hR
    obtain ⟨hRa, hRt⟩ := headCell_spec _ _ _ _ hR ν tr
    split
    · rename_i hM
      refine ⟨1, ?_⟩
      show (step M (.running c.q _)).isHalted = true
      simp only [step, Tape.atR, Side.denote] at hRa ⊢
      rw [hRa, hM]
      rfl
    · rename_i w q' hM
      refine ⟨1, ?_⟩
      show step M (.running c.q _) = _
      simp only [step, SCfg.denote, Tape.atR, Side.denote] at hRa hRt ⊢
      rw [hRa, hM]
      simp only [Tape.move, Tape.moveRight, flat, Seg.denote, List.cons_append, List.nil_append]
      rw [← hRt]
      cases hcase : (flat c.R.segs ν ++ tailOf c.R.free tr).tail <;> rfl
    · rename_i w q' hM
      split
      · trivial
      · rename_i b L' hL
        obtain ⟨hLa, hLt⟩ := headCell_spec _ _ _ _ hL ν tl
        refine ⟨1, ?_⟩
        show step M (.running c.q _) = _
        simp only [step, SCfg.denote, Tape.atR, Side.denote] at hRa hRt hLa hLt ⊢
        rw [hRa, hM]
        simp only [Tape.move, Tape.moveLeft, flat, Seg.denote, List.cons_append,
          List.nil_append, List.headD_cons, List.tail_cons]
        rw [← hRt, ← hLt, ← hLa]
        cases hcase : flat c.L.segs ν ++ tailOf c.L.free tl <;> rfl

/-- `k` machine steps. -/
def microN (M : TM m n) : Nat → SCfg m n → Res m n
  | 0, c => .run c
  | k + 1, c =>
    match micro M c with
    | .run c' => microN M k c'
    | r => r

theorem microN_good (M : TM m n) (ν : Nat → Nat) (tl tr : List (Fin n)) :
    ∀ (k : Nat) (c : SCfg m n), (microN M k c).Good M ν tl tr (c.denote ν tl tr)
  | 0, c => Reaches.refl M _
  | k + 1, c => by
    have h1 := micro_good M c ν tl tr
    unfold microN
    split
    · rename_i c' hc
      rw [hc] at h1
      exact Res.good_of_reaches h1 (microN_good M ν tl tr k c')
    · rename_i r hr
      revert h1
      cases hm : micro M c with
      | run c' => exact absurd hm (hr c')
      | halted => exact id
      | stuck => exact id

/-! ## Reshaping runs -/

/-- `k` leading cells, as a word, and what follows them. -/
def takeCells : Nat → List (Seg n) → Option (List (Fin n) × List (Seg n))
  | 0, ss => some ([], ss)
  | k + 1, .cell a :: ss =>
    match takeCells k ss with
    | some (u, rest) => some (a :: u, rest)
    | none => none
  | _ + 1, _ => none

omit [NeZero n] in
theorem takeCells_spec : ∀ (k : Nat) (ss : List (Seg n)) (u : List (Fin n)) (rest : List (Seg n)),
    takeCells k ss = some (u, rest) → ss = u.map Seg.cell ++ rest
  | 0, ss, u, rest, h => by
    simp only [takeCells, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | k + 1, .cell a :: ss, u, rest, h => by
    simp only [takeCells] at h
    split at h
    · rename_i u' rest' h'
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [takeCells_spec k ss u' rest' h']
      rfl
    · simp at h
  | k + 1, [], u, rest, h => by simp [takeCells] at h
  | k + 1, .run _ _ :: _, u, rest, h => by simp [takeCells] at h

/-- The local reshapings at the head of a list: `u^(e+1)` to `u u^e` (`0`) or `u^e u` (`1`),
    `u u^e` to `u^(e+1)` (`2`), `u^e u` to `u^(e+1)` (`3`). `k` is the length of `u` where
    the cells come first. -/
def reshapeHere (op k : Nat) (ss : List (Seg n)) : Option (List (Seg n)) :=
  match op, ss with
  | 0, .run u e :: rest => if 0 < e.c then some (u.map Seg.cell ++ .run u e.pred :: rest) else none
  | 1, .run u e :: rest => if 0 < e.c then some (.run u e.pred :: u.map Seg.cell ++ rest) else none
  | 2, ss =>
    match takeCells k ss with
    | some (u, .run v e :: rest) => if Seg.wordBeq u v then some (.run v e.succ :: rest) else none
    | _ => none
  | 3, .run u e :: rest =>
    match takeCells u.length rest with
    | some (v, rest') => if Seg.wordBeq v u then some (.run u e.succ :: rest') else none
    | none => none
  | _, _ => none

theorem reshapeHere_spec (op k : Nat) (ss ss' : List (Seg n)) (h : reshapeHere op k ss = some ss')
    (ν : Nat → Nat) : flat ss' ν = flat ss ν := by
  unfold reshapeHere at h
  split at h
  · rename_i u e rest
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      simp only [flat, Seg.denote, flat_append, flat_cells, ← Exp.eval_pred hc ν, pow,
        List.append_assoc]
    · simp at h
  · rename_i u e rest
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      simp only [flat, Seg.denote, flat_append, flat_cells, ← Exp.eval_pred hc ν, pow_succ',
        List.append_assoc]
    · simp at h
  · split at h
    · rename_i u v e rest hk
      split at h
      · rename_i hw
        simp only [Option.some.injEq] at h
        subst h
        rw [takeCells_spec _ _ _ _ hk, Seg.eq_of_wordBeq hw]
        simp only [flat, Seg.denote, flat_append, flat_cells, Exp.eval_succ, pow,
          List.append_assoc]
      · simp at h
    · simp at h
  · rename_i u e rest
    split at h
    · rename_i v rest' hk
      split at h
      · rename_i hw
        simp only [Option.some.injEq] at h
        subst h
        rw [takeCells_spec _ _ _ _ hk, Seg.eq_of_wordBeq hw]
        simp only [flat, Seg.denote, flat_append, flat_cells, Exp.eval_succ, pow_succ',
          List.append_assoc]
      · simp at h
    · simp at h
  · simp at h

/-- A reshaping at index `i` of a list. -/
def reshapeAt (op k : Nat) : Nat → List (Seg n) → Option (List (Seg n))
  | 0, ss => reshapeHere op k ss
  | i + 1, s :: ss =>
    match reshapeAt op k i ss with
    | some ss' => some (s :: ss')
    | none => none
  | _ + 1, [] => none

theorem reshapeAt_spec (op k : Nat) : ∀ (i : Nat) (ss ss' : List (Seg n)),
    reshapeAt op k i ss = some ss' → ∀ ν, flat ss' ν = flat ss ν
  | 0, ss, ss', h, ν => reshapeHere_spec op k ss ss' h ν
  | i + 1, s :: ss, ss', h, ν => by
    simp only [reshapeAt] at h
    split at h
    · rename_i ss'' h'
      simp only [Option.some.injEq] at h
      subst h
      simp only [flat, reshapeAt_spec op k i ss ss'' h' ν]
    · simp at h
  | i + 1, [], ss', h, ν => by simp [reshapeAt] at h

/-- Reshape the right side (`right`) or the left side. -/
def reshape (right : Bool) (op k i : Nat) (c : SCfg m n) : Res m n :=
  if right then
    match reshapeAt op k i c.R.segs with
    | some ss => .run ⟨c.q, c.L, ⟨ss, c.R.free⟩⟩
    | none => .stuck
  else
    match reshapeAt op k i c.L.segs with
    | some ss => .run ⟨c.q, ⟨ss, c.L.free⟩, c.R⟩
    | none => .stuck

theorem reshape_good (M : TM m n) (right : Bool) (op k i : Nat) (c : SCfg m n) (ν : Nat → Nat)
    (tl tr : List (Fin n)) : (reshape right op k i c).Good M ν tl tr (c.denote ν tl tr) := by
  unfold reshape
  split
  · split
    · rename_i ss h
      refine Reaches.of_eq ?_
      simp only [SCfg.denote, Side.denote, reshapeAt_spec op k i _ _ h ν]
    · trivial
  · split
    · rename_i ss h
      refine Reaches.of_eq ?_
      simp only [SCfg.denote, Side.denote, reshapeAt_spec op k i _ _ h ν]
    · trivial

/-! ## Applying a rule -/

/-- `p` is a prefix of `c`, segment for segment; what is left of `c`. -/
def matchPre : List (Seg n) → List (Seg n) → Option (List (Seg n))
  | [], cs => some cs
  | p :: ps, c :: cs => if Seg.beq p c then matchPre ps cs else none
  | _ :: _, [] => none

omit [NeZero n] in
theorem matchPre_spec : ∀ (ps cs xs : List (Seg n)), matchPre ps cs = some xs →
    ∀ ν, flat cs ν = flat ps ν ++ flat xs ν
  | [], cs, xs, h, ν => by
    simp only [matchPre, Option.some.injEq] at h
    subst h
    rfl
  | p :: ps, c :: cs, xs, h, ν => by
    simp only [matchPre] at h
    split at h
    · rename_i hb
      simp only [flat, Seg.denote_beq hb ν, matchPre_spec ps cs xs h ν, List.append_assoc]
    · simp at h
  | _ :: _, [], xs, h, ν => by simp [matchPre] at h

/-- A side of a rule's left-hand side against a side of the current configuration: what of
    the current side lies beyond the match. A blank end of the rule matches only a blank end
    with nothing before it. -/
def matchSide (pat cur : Side n) : Option (List (Seg n)) :=
  match matchPre pat.segs cur.segs with
  | none => none
  | some xs => if pat.free then some xs else if xs.isEmpty && !cur.free then some [] else none

/-- The side of the rule's right-hand side after the match. -/
def buildSide (pat rhs cur : Side n) (xs : List (Seg n)) : Side n :=
  if pat.free && rhs.free then ⟨rhs.segs ++ xs, cur.free⟩ else ⟨rhs.segs, false⟩

/-- The tail the rule is used at. -/
def tailFor (pat cur : Side n) (xs : List (Seg n)) (ν : Nat → Nat) (t : List (Fin n)) :
    List (Fin n) :=
  if pat.free then flat xs ν ++ tailOf cur.free t else []

theorem matchSide_lhs (pat cur : Side n) (xs : List (Seg n)) (h : matchSide pat cur = some xs)
    (ν : Nat → Nat) (t : List (Fin n)) :
    cur.denote ν t = pat.denote ν (tailFor pat cur xs ν t) := by
  unfold matchSide at h
  split at h
  · simp at h
  · rename_i xs' hm
    have hs := matchPre_spec _ _ _ hm ν
    unfold tailFor
    cases hp : pat.free with
    | true =>
      simp only [hp, if_true, Option.some.injEq] at h
      subst h
      simp only [Side.denote, hs, tailOf, hp, if_true, List.append_assoc]
    | false =>
      simp only [hp, Bool.false_eq_true, if_false] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
        obtain ⟨rfl, hf⟩ := hc
        simp only [Side.denote, hs, hf, tailOf, hp, Bool.false_eq_true, if_false, flat,
          List.append_nil]
      · simp at h

omit [NeZero n] in
theorem buildSide_rhs (pat rhs cur : Side n) (xs : List (Seg n)) (ν : Nat → Nat)
    (t : List (Fin n)) :
    (buildSide pat rhs cur xs).denote ν t = rhs.denote ν (tailFor pat cur xs ν t) := by
  unfold buildSide tailFor
  cases hp : pat.free <;> cases hr : rhs.free <;>
    simp [Side.denote, tailOf, hr, flat_append, List.append_assoc]

/-- Apply a rule, its left-hand side already instantiated. -/
def applyInst (l : SCfg m n) (rhs : Option (SCfg m n)) (c : SCfg m n) : Res m n :=
  if l.q.val == c.q.val then
    match matchSide l.L c.L, matchSide l.R c.R with
    | some xl, some xr =>
      match rhs with
      | none => .halted
      | some d => .run ⟨d.q, buildSide l.L d.L c.L xl, buildSide l.R d.R c.R xr⟩
    | _, _ => .stuck
  else .stuck

/-- `r` at the instance `σ`. -/
def applyRule (r : Rule m n) (σ : List Exp) (c : SCfg m n) : Res m n :=
  applyInst (r.lhs.subst σ) (r.rhs.map (SCfg.subst σ)) c

theorem applyRule_good (M : TM m n) (r : Rule m n) (σ : List Exp) (c : SCfg m n)
    (ν : Nat → Nat) (tl tr : List (Fin n)) (hr : r.InstHolds M (Exp.evalSub σ ν)) :
    (applyRule r σ c).Good M ν tl tr (c.denote ν tl tr) := by
  unfold applyRule applyInst
  split
  · rename_i hq
    split
    · rename_i xl xr hl hr'
      have hL := matchSide_lhs _ _ _ hl ν tl
      have hR := matchSide_lhs _ _ _ hr' ν tr
      have hcq : c.q = r.lhs.q := (Fin.ext (by simpa [SCfg.subst] using hq)).symm
      have hc : c.denote ν tl tr = r.lhs.denote (Exp.evalSub σ ν)
          (tailFor (r.lhs.subst σ).L c.L xl ν tl) (tailFor (r.lhs.subst σ).R c.R xr ν tr) := by
        rw [← SCfg.denote_subst]
        simp only [SCfg.denote, hL, hR, hcq, SCfg.subst]
      have hinst := hr (tailFor (r.lhs.subst σ).L c.L xl ν tl)
        (tailFor (r.lhs.subst σ).R c.R xr ν tr)
      cases hrhs : r.rhs with
      | none =>
        rw [hrhs] at hinst
        simp only [Option.map_none]
        show Halts M (c.denote ν tl tr)
        rw [hc]
        exact hinst
      | some d =>
        rw [hrhs] at hinst
        simp only [Option.map_some, Outcome] at hinst
        show Reaches M (c.denote ν tl tr) _
        rw [hc]
        refine Reaches.trans hinst (Reaches.of_eq ?_)
        rw [← SCfg.denote_subst]
        simp only [SCfg.denote, SCfg.subst,
          buildSide_rhs _ _ _ _ ν]
    · trivial
  · trivial

/-! ## Crossing a run -/

/-- All cells, as a word. -/
def cellsOf : List (Seg n) → Option (List (Fin n))
  | [] => some []
  | .cell a :: ss =>
    match cellsOf ss with
    | some u => some (a :: u)
    | none => none
  | .run _ _ :: _ => none

omit [NeZero n] in
theorem cellsOf_spec : ∀ (ss : List (Seg n)) (u : List (Fin n)), cellsOf ss = some u →
    ss = u.map Seg.cell
  | [], u, h => by
    simp only [cellsOf, Option.some.injEq] at h
    subst h
    rfl
  | .cell a :: ss, u, h => by
    simp only [cellsOf] at h
    split at h
    · rename_i u' h'
      simp only [Option.some.injEq] at h
      subst h
      rw [cellsOf_spec ss u' h']
      rfl
    · simp at h
  | .run _ _ :: _, u, h => by simp [cellsOf] at h

/-- `ctx` is a prefix of `w`: the rest of `w`. -/
def dropPre : List (Fin n) → List (Fin n) → Option (List (Fin n))
  | [], w => some w
  | x :: xs, y :: ys => if x.val == y.val then dropPre xs ys else none
  | _ :: _, [] => none

omit [NeZero n] in
theorem dropPre_spec : ∀ (ctx w x : List (Fin n)), dropPre ctx w = some x → w = ctx ++ x
  | [], w, x, h => by
    simp only [dropPre, Option.some.injEq] at h
    subst h
    rfl
  | a :: as, b :: bs, x, h => by
    simp only [dropPre] at h
    split at h
    · rename_i hab
      simp only [beq_iff_eq] at hab
      rw [dropPre_spec as bs x h, Fin.ext hab]
      rfl
    · simp at h
  | _ :: _, [], x, h => by simp [dropPre] at h

/-- The shape of a rightward crossing: `ctx … q u …` to `ctx x … q …`, all cells, both tails
    free, the same state. Gives `(ctx, u, x)`. -/
def crossR (r : Rule m n) : Option (List (Fin n) × List (Fin n) × List (Fin n)) :=
  match r.rhs with
  | none => none
  | some d =>
    if r.lhs.L.free && r.lhs.R.free && d.L.free && d.R.free && r.lhs.q.val == d.q.val
      && d.R.segs.isEmpty then
      match cellsOf r.lhs.L.segs, cellsOf r.lhs.R.segs, cellsOf d.L.segs with
      | some ctx, some u, some cx =>
        match dropPre ctx cx with
        | some x => some (ctx, u, x)
        | none => none
      | _, _, _ => none
    else none

/-- The shape of a leftward crossing: `… u q ctx …` to `… q ctx x …`. Gives `(ctx, u, x)`. -/
def crossL (r : Rule m n) : Option (List (Fin n) × List (Fin n) × List (Fin n)) :=
  match r.rhs with
  | none => none
  | some d =>
    if r.lhs.L.free && r.lhs.R.free && d.L.free && d.R.free && r.lhs.q.val == d.q.val
      && d.L.segs.isEmpty then
      match cellsOf r.lhs.R.segs, cellsOf r.lhs.L.segs, cellsOf d.R.segs with
      | some ctx, some u, some cx =>
        match dropPre ctx cx with
        | some x => some (ctx, u, x)
        | none => none
      | _, _, _ => none
    else none

theorem crossR_spec {M : TM m n} {r : Rule m n} {ctx u x : List (Fin n)}
    (h : crossR r = some (ctx, u, x)) (hr : r.Holds M) (tl tr : List (Fin n)) :
    Reaches M (.running r.lhs.q (Tape.atR (ctx ++ tl) (u ++ tr)))
      (.running r.lhs.q (Tape.atR (ctx ++ x ++ tl) tr)) := by
  unfold crossR at h
  split at h
  · simp at h
  · rename_i d hd
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
      obtain ⟨⟨⟨⟨⟨hlL, hlR⟩, hdL⟩, hdR⟩, hq⟩, hR0⟩ := hc
      split at h
      · rename_i ctx' u' cx h1 h2 h3
        split at h
        · rename_i x' h4
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hi := hr (fun _ => 0) tl tr
          rw [hd] at hi
          simp only [Outcome] at hi
          have e1 := cellsOf_spec _ _ h1
          have e2 := cellsOf_spec _ _ h2
          have e3 := cellsOf_spec _ _ h3
          have e4 := dropPre_spec _ _ _ h4
          simp only [SCfg.denote, Side.denote, e1, e2, e3, e4, hR0, flat_cells, tailOf, hlL, hlR,
            hdL, hdR, if_true, flat, List.nil_append] at hi
          rw [← Fin.ext hq] at hi
          simpa [List.append_assoc] using hi
        · simp at h
      · simp at h
    · simp at h

theorem crossL_spec {M : TM m n} {r : Rule m n} {ctx u x : List (Fin n)}
    (h : crossL r = some (ctx, u, x)) (hr : r.Holds M) (tl tr : List (Fin n)) :
    Reaches M (.running r.lhs.q (Tape.atR (u ++ tl) (ctx ++ tr)))
      (.running r.lhs.q (Tape.atR tl (ctx ++ x ++ tr))) := by
  unfold crossL at h
  split at h
  · simp at h
  · rename_i d hd
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
      obtain ⟨⟨⟨⟨⟨hlL, hlR⟩, hdL⟩, hdR⟩, hq⟩, hL0⟩ := hc
      split at h
      · rename_i ctx' u' cx h1 h2 h3
        split at h
        · rename_i x' h4
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hi := hr (fun _ => 0) tl tr
          rw [hd] at hi
          simp only [Outcome] at hi
          have e1 := cellsOf_spec _ _ h1
          have e2 := cellsOf_spec _ _ h2
          have e3 := cellsOf_spec _ _ h3
          have e4 := dropPre_spec _ _ _ h4
          simp only [SCfg.denote, Side.denote, e1, e2, e3, e4, hL0, flat_cells, tailOf, hlL, hlR,
            hdL, hdR, if_true, flat, List.nil_append] at hi
          rw [← Fin.ext hq] at hi
          simpa [List.append_assoc] using hi
        · simp at h
      · simp at h
    · simp at h

theorem pow_comm {α : Type} (x : List α) : ∀ k : Nat, pow x k ++ x = x ++ pow x k
  | 0 => by simp [pow]
  | k + 1 => by
    show (x ++ pow x k) ++ x = x ++ (x ++ pow x k)
    rw [List.append_assoc, pow_comm x k]

/-- A rightward crossing crosses `u^k`, leaving `x^k` behind the context. -/
theorem crossR_iter (M : TM m n) (q : Fin m) (ctx u x : List (Fin n))
    (h1 : ∀ tl tr, Reaches M (.running q (Tape.atR (ctx ++ tl) (u ++ tr)))
      (.running q (Tape.atR (ctx ++ x ++ tl) tr))) :
    ∀ (k : Nat) (tl tr : List (Fin n)), Reaches M (.running q (Tape.atR (ctx ++ tl) (pow u k ++ tr)))
      (.running q (Tape.atR (ctx ++ pow x k ++ tl) tr))
  | 0, tl, tr => by simpa [pow] using Reaches.refl M _
  | k + 1, tl, tr => by
    have a := h1 tl (pow u k ++ tr)
    have b := crossR_iter M q ctx u x h1 k (x ++ tl) tr
    refine Reaches.trans (by simpa [pow, List.append_assoc] using a) ?_
    have e : ctx ++ pow x k ++ (x ++ tl) = ctx ++ pow x (k + 1) ++ tl := by
      simp only [pow, ← pow_comm x k, List.append_assoc]
    rw [← e]
    simpa [List.append_assoc] using b

/-- A leftward crossing crosses `u^k` on the left, leaving `x^k` behind the context. -/
theorem crossL_iter (M : TM m n) (q : Fin m) (ctx u x : List (Fin n))
    (h1 : ∀ tl tr, Reaches M (.running q (Tape.atR (u ++ tl) (ctx ++ tr)))
      (.running q (Tape.atR tl (ctx ++ x ++ tr)))) :
    ∀ (k : Nat) (tl tr : List (Fin n)), Reaches M (.running q (Tape.atR (pow u k ++ tl) (ctx ++ tr)))
      (.running q (Tape.atR tl (ctx ++ pow x k ++ tr)))
  | 0, tl, tr => by simpa [pow] using Reaches.refl M _
  | k + 1, tl, tr => by
    have a := h1 (pow u k ++ tl) tr
    have b := crossL_iter M q ctx u x h1 k tl (x ++ tr)
    refine Reaches.trans (by simpa [pow, List.append_assoc] using a) ?_
    have e : ctx ++ pow x k ++ (x ++ tr) = ctx ++ pow x (k + 1) ++ tr := by
      simp only [pow, ← pow_comm x k, List.append_assoc]
    rw [← e]
    simpa [List.append_assoc] using b

/-- Cross the run at the head of the right side with rightward crossing `r`. -/
def iterR (r : Rule m n) (c : SCfg m n) : Res m n :=
  match crossR r with
  | none => .stuck
  | some (ctx, u, x) =>
    if r.lhs.q.val == c.q.val then
      match c.R.segs with
      | .run v e :: rest =>
        if Seg.wordBeq u v then
          match matchPre (ctx.map Seg.cell) c.L.segs with
          | some lrest =>
            .run ⟨c.q, ⟨ctx.map Seg.cell ++ .run x e :: lrest, c.L.free⟩, ⟨rest, c.R.free⟩⟩
          | none => .stuck
        else .stuck
      | _ => .stuck
    else .stuck

/-- Cross the run at the head of the left side with leftward crossing `r`. -/
def iterL (r : Rule m n) (c : SCfg m n) : Res m n :=
  match crossL r with
  | none => .stuck
  | some (ctx, u, x) =>
    if r.lhs.q.val == c.q.val then
      match c.L.segs with
      | .run v e :: rest =>
        if Seg.wordBeq u v then
          match matchPre (ctx.map Seg.cell) c.R.segs with
          | some rrest =>
            .run ⟨c.q, ⟨rest, c.L.free⟩, ⟨ctx.map Seg.cell ++ .run x e :: rrest, c.R.free⟩⟩
          | none => .stuck
        else .stuck
      | _ => .stuck
    else .stuck

theorem iterR_good (M : TM m n) (r : Rule m n) (hr : r.Holds M) (c : SCfg m n) (ν : Nat → Nat)
    (tl tr : List (Fin n)) : (iterR r c).Good M ν tl tr (c.denote ν tl tr) := by
  unfold iterR
  split
  · trivial
  · rename_i ctx u x hx
    split
    · rename_i hq
      have hcq : c.q = r.lhs.q := (Fin.ext (by simpa using hq)).symm
      split
      · rename_i v e rest hR
        split
        · rename_i hw
          split
          · rename_i lrest hl
            have hls := matchPre_spec _ _ _ hl ν
            have it := crossR_iter M r.lhs.q ctx u x (crossR_spec hx hr) (e.eval ν)
              (flat lrest ν ++ tailOf c.L.free tl) (flat rest ν ++ tailOf c.R.free tr)
            show Reaches M (.running c.q _) (.running c.q _)
            simp only [SCfg.denote, Side.denote, hR, hls, flat, Seg.denote, flat_append, flat_cells,
              Seg.eq_of_wordBeq hw, hcq, List.append_assoc] at it ⊢
            simpa [Seg.eq_of_wordBeq hw, List.append_assoc] using it
          · trivial
        · trivial
      · trivial
    · trivial

theorem iterL_good (M : TM m n) (r : Rule m n) (hr : r.Holds M) (c : SCfg m n) (ν : Nat → Nat)
    (tl tr : List (Fin n)) : (iterL r c).Good M ν tl tr (c.denote ν tl tr) := by
  unfold iterL
  split
  · trivial
  · rename_i ctx u x hx
    split
    · rename_i hq
      have hcq : c.q = r.lhs.q := (Fin.ext (by simpa using hq)).symm
      split
      · rename_i v e rest hL
        split
        · rename_i hw
          split
          · rename_i rrest hrr
            have hrs := matchPre_spec _ _ _ hrr ν
            have it := crossL_iter M r.lhs.q ctx u x (crossL_spec hx hr) (e.eval ν)
              (flat rest ν ++ tailOf c.L.free tl) (flat rrest ν ++ tailOf c.R.free tr)
            show Reaches M (.running c.q _) (.running c.q _)
            simp only [SCfg.denote, Side.denote, hL, hrs, flat, Seg.denote, flat_append, flat_cells,
              Seg.eq_of_wordBeq hw, hcq, List.append_assoc] at it ⊢
            simpa [Seg.eq_of_wordBeq hw, List.append_assoc] using it
          · trivial
        · trivial
      · trivial
    · trivial

/-! ## Certificates -/

/-- One step of a certificate. `reshape right op k i`: see `reshapeHere`. -/
inductive Step where
  | micro (k : Nat)
  | reshape (right : Bool) (op k i : Nat)
  | apply (j : Nat) (σ : List Exp)
  | iterR (j : Nat)
  | iterL (j : Nat)
  | self (σ : List Exp)
  deriving Repr

/-- One certificate step. `rs` are the rules proved so far; `self` is the rule being proved by
    induction on variable `k`, if it is. -/
def step1 (M : TM m n) (rs : List (Rule m n)) (self : Option (Rule m n × Nat)) (c : SCfg m n) :
    Step → Res m n
  | .micro k => microN M k c
  | .reshape right op k i => reshape right op k i c
  | .apply j σ =>
    match Exp.nth rs j with
    | some r => applyRule r σ c
    | none => .stuck
  | .iterR j =>
    match Exp.nth rs j with
    | some r => iterR r c
    | none => .stuck
  | .iterL j =>
    match Exp.nth rs j with
    | some r => iterL r c
    | none => .stuck
  | .self σ =>
    match self with
    | some (r, k) => if Exp.beq (Exp.look σ k) (Exp.var k) then applyRule r σ c else .stuck
    | none => .stuck

def exec (M : TM m n) (rs : List (Rule m n)) (self : Option (Rule m n × Nat)) :
    SCfg m n → List Step → Res m n
  | c, [] => .run c
  | c, s :: ss =>
    match step1 M rs self c s with
    | .run c' => exec M rs self c' ss
    | r => r

theorem nth_mem {α : Type} : ∀ {l : List α} {j : Nat} {x : α}, Exp.nth l j = some x → x ∈ l
  | [], _, _, h => by simp [Exp.nth] at h
  | y :: ys, 0, x, h => by
    simp only [Exp.nth, Option.some.injEq] at h
    subst h
    exact List.mem_cons_self
  | y :: ys, j + 1, x, h => List.mem_cons_of_mem _ (nth_mem (l := ys) h)

/-- What the induction hypothesis gives: the rule at every value of its variables that agrees
    with `ν` on the induction variable. -/
def SelfOK (M : TM m n) (ν : Nat → Nat) : Option (Rule m n × Nat) → Prop
  | none => True
  | some (r, k) => ∀ ν', ν' k = ν k → r.InstHolds M ν'

theorem evalSub_look {σ : List Exp} {k : Nat} (h : Exp.beq (Exp.look σ k) (Exp.var k) = true)
    (ν : Nat → Nat) : Exp.evalSub σ ν k = ν k := by
  simp only [Exp.evalSub, Exp.eval_beq h, Exp.eval_var]

theorem step1_good (M : TM m n) (rs : List (Rule m n)) (hrs : ∀ r ∈ rs, r.Holds M)
    (self : Option (Rule m n × Nat)) (ν : Nat → Nat) (hself : SelfOK M ν self)
    (tl tr : List (Fin n)) (c : SCfg m n) :
    ∀ s : Step, (step1 M rs self c s).Good M ν tl tr (c.denote ν tl tr)
  | .micro k => microN_good M ν tl tr k c
  | .reshape right op k i => reshape_good M right op k i c ν tl tr
  | .apply j σ => by
    simp only [step1]
    split
    · rename_i r hj
      exact applyRule_good M r σ c ν tl tr (hrs r (nth_mem hj) _)
    · trivial
  | .iterR j => by
    simp only [step1]
    split
    · rename_i r hj
      exact iterR_good M r (hrs r (nth_mem hj)) c ν tl tr
    · trivial
  | .iterL j => by
    simp only [step1]
    split
    · rename_i r hj
      exact iterL_good M r (hrs r (nth_mem hj)) c ν tl tr
    · trivial
  | .self σ => by
    simp only [step1]
    split
    · rename_i r k
      split
      · rename_i hb
        exact applyRule_good M r σ c ν tl tr (hself _ (evalSub_look hb ν))
      · trivial
    · trivial

theorem exec_good (M : TM m n) (rs : List (Rule m n)) (hrs : ∀ r ∈ rs, r.Holds M)
    (self : Option (Rule m n × Nat)) (ν : Nat → Nat) (hself : SelfOK M ν self)
    (tl tr : List (Fin n)) : ∀ (c : SCfg m n) (ss : List Step),
    (exec M rs self c ss).Good M ν tl tr (c.denote ν tl tr)
  | c, [] => Reaches.refl M _
  | c, s :: ss => by
    have h1 := step1_good M rs hrs self ν hself tl tr c s
    unfold exec
    split
    · rename_i c' hc
      rw [hc] at h1
      exact Res.good_of_reaches h1 (exec_good M rs hrs self ν hself tl tr c' ss)
    · rename_i r hr
      revert h1
      cases hm : step1 M rs self c s with
      | run c' => exact absurd hm (hr c')
      | halted => exact id
      | stuck => exact id

/-- How a rule is proved: one run, or induction on variable `k` with a run for `k = 0` and one
    for `k + 1` that may use the rule at `k`. -/
inductive Cert where
  | direct (steps : List Step)
  | induct (k : Nat) (base step : List Step)
  deriving Repr

/-- The segments with every run that is empty at all values (no word, or exponent `0`) left
    out. -/
def dropEmpty : List (Seg n) → List (Seg n)
  | [] => []
  | .cell a :: ss => .cell a :: dropEmpty ss
  | .run u e :: ss =>
    if u.isEmpty || (e.c == 0 && Exp.allZero e.a) then dropEmpty ss else .run u e :: dropEmpty ss

omit [NeZero n] in
theorem flat_dropEmpty : ∀ (ss : List (Seg n)) (ν : Nat → Nat), flat (dropEmpty ss) ν = flat ss ν
  | [], _ => rfl
  | .cell a :: ss, ν => by simp [dropEmpty, flat, flat_dropEmpty ss ν]
  | .run u e :: ss, ν => by
    simp only [dropEmpty]
    split
    · rename_i h
      simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with h | ⟨h0, hz⟩
      · subst h
        simp [flat, Seg.denote, pow_nil, flat_dropEmpty ss ν]
      · simp [flat, Seg.denote, Exp.eval_allZero h0 hz, pow, flat_dropEmpty ss ν]
    · simp [flat, flat_dropEmpty ss ν]

def SCfg.norm (c : SCfg m n) : SCfg m n :=
  ⟨c.q, ⟨dropEmpty c.L.segs, c.L.free⟩, ⟨dropEmpty c.R.segs, c.R.free⟩⟩

theorem SCfg.denote_norm (c : SCfg m n) (ν : Nat → Nat) (tl tr : List (Fin n)) :
    c.norm.denote ν tl tr = c.denote ν tl tr := by
  simp only [SCfg.norm, SCfg.denote, Side.denote, flat_dropEmpty]

/-- The run ended where the rule says, up to empty runs. -/
def finishOK (rhs : Option (SCfg m n)) (r : Res m n) : Bool :=
  match rhs, r with
  | some d, .run c => c.norm.beq d.norm
  | none, .halted => true
  | _, _ => false

theorem finishOK_spec {M : TM m n} {ν : Nat → Nat} {tl tr : List (Fin n)} {c0 : Config m n}
    {rhs : Option (SCfg m n)} {r : Res m n} (h : finishOK rhs r = true)
    (hg : r.Good M ν tl tr c0) : Outcome M c0 ν tl tr rhs := by
  cases rhs with
  | none =>
    cases r with
    | halted => exact hg
    | run c => simp [finishOK] at h
    | stuck => simp [finishOK] at h
  | some d =>
    cases r with
    | run c =>
      simp only [finishOK] at h
      show Reaches M c0 (d.denote ν tl tr)
      rw [← SCfg.denote_norm d, ← SCfg.denote_beq h, SCfg.denote_norm]
      exact hg
    | halted => simp [finishOK] at h
    | stuck => simp [finishOK] at h

/-- The substitution `xₖ ↦ e`, everything else fixed. -/
def at_ (k : Nat) (e : Exp) : List Exp := (List.range k).map Exp.var ++ [e]

theorem nth_append_left {α : Type} : ∀ (l l' : List α) (i : Nat), i < l.length →
    Exp.nth (l ++ l') i = Exp.nth l i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | x :: xs, l', 0, _ => rfl
  | x :: xs, l', i + 1, h => nth_append_left xs l' i (Nat.lt_of_succ_lt_succ h)

theorem nth_append_right {α : Type} : ∀ (l l' : List α) (i : Nat),
    Exp.nth (l ++ l') (l.length + i) = Exp.nth l' i
  | [], _, i => by simp
  | _ :: xs, l', i => by
    rw [List.length_cons, Nat.add_right_comm]
    exact nth_append_right xs l' i

theorem nth_map_range : ∀ (k i : Nat) (f : Nat → Exp), i < k →
    Exp.nth ((List.range k).map f) i = some (f i) := by
  intro k i f h
  have : ∀ (l : List Nat), ∀ j (hj : j < l.length), Exp.nth (l.map f) j = some (f (l.get ⟨j, hj⟩)) := by
    intro l
    induction l with
    | nil => intro j hj; exact absurd hj (Nat.not_lt_zero _)
    | cons x xs ih =>
      intro j hj
      cases j with
      | zero => rfl
      | succ j => exact ih j (Nat.lt_of_succ_lt_succ hj)
  have h' : i < (List.range k).length := by simpa using h
  rw [this _ i h']
  simp

theorem evalSub_at (k : Nat) (e : Exp) (ν : Nat → Nat) (i : Nat) :
    Exp.evalSub (at_ k e) ν i = if i = k then e.eval ν else ν i := by
  simp only [Exp.evalSub, Exp.look, at_]
  by_cases hik : i < k
  · rw [nth_append_left _ _ _ (by simpa using hik), nth_map_range k i Exp.var hik]
    simp only [Exp.eval_var]
    rw [if_neg (Nat.ne_of_lt hik)]
  · by_cases hk : i = k
    · subst hk
      have := nth_append_right ((List.range i).map Exp.var) [e] 0
      simp only [List.length_map, List.length_range, Nat.add_zero] at this
      rw [this]
      simp [Exp.nth]
    · have hgt : k < i := by omega
      obtain ⟨j, rfl⟩ : ∃ j, i = k + 1 + j := ⟨i - (k + 1), by omega⟩
      have := nth_append_right ((List.range k).map Exp.var) [e] (1 + j)
      simp only [List.length_map, List.length_range] at this
      rw [show k + 1 + j = k + (1 + j) by omega, this]
      simp only [show 1 + j = j + 1 by omega, Exp.nth, Exp.eval_var]
      rw [if_neg (by omega)]

/-- A rule list in which each rule's certificate checks against the rules before it. -/
def checkRule (M : TM m n) (rs : List (Rule m n)) (r : Rule m n) : Cert → Bool
  | .direct steps => finishOK r.rhs (exec M rs none r.lhs steps)
  | .induct k base step =>
    finishOK (r.rhs.map (SCfg.subst (at_ k (Exp.const 0))))
        (exec M rs none (r.lhs.subst (at_ k (Exp.const 0))) base) &&
      finishOK (r.rhs.map (SCfg.subst (at_ k (Exp.succ (Exp.var k)))))
        (exec M rs (some (r, k)) (r.lhs.subst (at_ k (Exp.succ (Exp.var k)))) step)

theorem holds_of_exec {M : TM m n} {lhs : SCfg m n} {rhs : Option (SCfg m n)} {ν : Nat → Nat}
    {self : Option (Rule m n × Nat)} {rs : List (Rule m n)} {steps : List Step}
    (hrs : ∀ r ∈ rs, r.Holds M) (hself : SelfOK M ν self)
    (h : finishOK rhs (exec M rs self lhs steps) = true) (tl tr : List (Fin n)) :
    Outcome M (lhs.denote ν tl tr) ν tl tr rhs :=
  finishOK_spec h (exec_good M rs hrs self ν hself tl tr lhs steps)

theorem instHolds_of_run {M : TM m n} {r : Rule m n} {σ : List Exp} {ν : Nat → Nat}
    {self : Option (Rule m n × Nat)} {rs : List (Rule m n)} {steps : List Step}
    (hrs : ∀ r ∈ rs, r.Holds M) (hself : SelfOK M ν self)
    (h : finishOK (r.rhs.map (SCfg.subst σ)) (exec M rs self (r.lhs.subst σ) steps) = true) :
    r.InstHolds M (Exp.evalSub σ ν) := by
  intro tl tr
  have hf := holds_of_exec hrs hself h tl tr
  rw [SCfg.denote_subst] at hf
  cases hrhs : r.rhs with
  | none =>
    rw [hrhs] at hf
    exact hf
  | some d =>
    rw [hrhs] at hf
    simp only [Option.map_some, Outcome, SCfg.denote_subst] at hf ⊢
    exact hf

theorem checkRule_sound (M : TM m n) (rs : List (Rule m n)) (hrs : ∀ r ∈ rs, r.Holds M)
    (r : Rule m n) : ∀ cert : Cert, checkRule M rs r cert = true → r.Holds M
  | .direct steps, h => by
    intro ν tl tr
    exact holds_of_exec (ν := ν) (self := none) hrs trivial h tl tr
  | .induct k base step, h => by
    simp only [checkRule, Bool.and_eq_true] at h
    obtain ⟨hb, hs⟩ := h
    have key : ∀ N ν, ν k = N → r.InstHolds M ν := by
      intro N
      induction N with
      | zero =>
        intro ν hν
        have := instHolds_of_run (ν := ν) (self := none) hrs trivial hb
        have e : Exp.evalSub (at_ k (Exp.const 0)) ν = ν := by
          funext i
          rw [evalSub_at, Exp.eval_const]
          split
          · subst_vars; exact hν.symm
          · rfl
        rwa [e] at this
      | succ N ih =>
        intro ν hν
        let ν₀ : Nat → Nat := fun i => if i = k then N else ν i
        have hself : SelfOK M ν₀ (some (r, k)) := by
          intro ν' h'
          apply ih
          rw [h']
          simp [ν₀]
        have := instHolds_of_run (ν := ν₀) hrs hself hs
        have e : Exp.evalSub (at_ k (Exp.succ (Exp.var k))) ν₀ = ν := by
          funext i
          rw [evalSub_at, Exp.eval_succ, Exp.eval_var]
          by_cases hi : i = k
          · subst hi
            simp [ν₀, hν]
          · simp [ν₀, hi]
        rwa [e] at this
    intro ν
    exact key (ν k) ν rfl

/-- Check a list of rules, each against the ones before it. -/
def checkRulesFrom (M : TM m n) : List (Rule m n) → List (Rule m n × Cert) → Bool
  | _, [] => true
  | done, (r, c) :: rest => checkRule M done r c && checkRulesFrom M (done ++ [r]) rest

def checkRules (M : TM m n) (rules : List (Rule m n × Cert)) : Bool := checkRulesFrom M [] rules

theorem checkRulesFrom_sound (M : TM m n) : ∀ (done : List (Rule m n)) (rules : List (Rule m n × Cert)),
    (∀ r ∈ done, r.Holds M) → checkRulesFrom M done rules = true →
    ∀ p ∈ rules, p.1.Holds M
  | _, [], _, _, p, hp => absurd hp List.not_mem_nil
  | done, (r, c) :: rest, hd, h, p, hp => by
    simp only [checkRulesFrom, Bool.and_eq_true] at h
    have hr := checkRule_sound M done hd r c h.1
    have hd' : ∀ r' ∈ done ++ [r], r'.Holds M := by
      intro r' hr'
      rcases List.mem_append.1 hr' with h' | h'
      · exact hd r' h'
      · rw [List.mem_singleton.1 h']; exact hr
    rcases List.mem_cons.1 hp with rfl | hp'
    · exact hr
    · exact checkRulesFrom_sound M (done ++ [r]) rest hd' h.2 p hp'

/-- Every rule of a list that passes `checkRules` holds. -/
theorem checkRules_sound {M : TM m n} {rules : List (Rule m n × Cert)}
    (h : checkRules M rules = true) : ∀ p ∈ rules, p.1.Holds M :=
  checkRulesFrom_sound M [] rules (fun _ h => absurd h List.not_mem_nil) h

/-- Rule `i` of a list that passes. -/
theorem holds_of_check {M : TM m n} {rules : List (Rule m n × Cert)}
    (h : checkRules M rules = true) {i : Nat} {p : Rule m n × Cert}
    (hi : Exp.nth rules i = some p) : p.1.Holds M :=
  checkRules_sound h p (nth_mem hi)

end Macro
end Utmost
