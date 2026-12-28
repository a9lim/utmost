import Utmost.Local
import Utmost.Position

/-!
# The walk family

`decidability/targets/4x2-walk.md`; the prototype is
`decidability/docket4x2/walkabs.py` and certificates come from
`decidability/docket4x2/walkcert.py`. The argument is the one
`Decidability.M4N2.Docket.Zigzag6` makes for one machine, turned into finite
checks of a certificate.

Visits go to the left; with `mirror` set the certificate is for `M.reflect`,
and `haltsFrom_reflect` carries the decision back. A *visit* starts when a
move to the left enters a state on the first cell of a word `L`
(`Tape.atL L R`), and *comes back* when the head steps right off that cell
onto the first cell of `R`, which the visit never reads.

- **Tails.** `tails` lists words with blanks beyond them, and `inR` matches
  a word up to blanks at its end (`ez`). `tailOK` simulates the visit from
  every left-entered state on every tail (`bsim`, which keeps the cells
  between the head and the starting cell on its right): it halts, escapes or
  comes back leaving a tail, and the table covers how it ends.
- **Escapes.** `esc` holds states whose moves on blanks go left for ever
  (`escOK`). In one of them, on a blank with only blanks on its left, the
  machine never halts (`esc_not_halts`). `tcs` holds translated cyclers: a
  state, the cells right of the head (nearest first) and a number of steps.
  On a blank with only blanks on its left and those cells on its right, the
  run takes that many steps without reading past them and arrives at a
  blank with only blanks on its left again, in a state and with cells on
  its right that `tcs` holds (`tsim`, `tcOK`); so it never halts either.
- **The cell process.** At a cell holding `x`, state `q` moving left and
  writing `w` starts a sub-visit one cell further on; when it comes back in
  `r`, the head is at `(r, w)`. The sub-visit comes back only as the table
  says, so a cell process is a path of `refs`'s recursion, and `procOK`
  (every `refs` from the empty prefix succeeds within the fuel) bounds it:
  a visit makes finitely many sub-visits (`cell_lands`, by induction on the
  fuel). Visits on `v` followed by a tail end, leaving `|v|` cells and a
  tail (`visit`, by induction on `|v|`, with the tails as the base case).
- **The table.** A key is a left-entered state and a prefix of at most `K`
  cells (`pre`, blanks beyond the word). `get` gives its outcomes: `none` for
  a halt, `some (r, p)` for coming back in `r` leaving a word with prefix
  `p`. Escapes are left out, since nothing has to cover them. `keyOK` closes
  a key under `proc`, the cell process with sub-visits looked up in the
  table, and `refs` says that the keys it looks up are there. `Visit`
  carries, beside how a visit ends, that every key with a prefix of its word
  covers that.
- **The walk.** With the cells right of the head blank, the run is a walk
  over (arrival state, left word), and `proc` from a blank cell is one step
  of it, abstracted. `glider` is a set of abstract arrivals that the step
  keeps inside it, with no halt (`gliderOK`). `nodes` are the other arrivals
  the walk reaches, each with a depth that falls along every step that does
  not enter the glider (`nodesOK`), and every right-entered state starts at
  a node with the empty prefix (`startOK`).

`settles`: every run halts, escapes, or meets the glider (the head on the
blank right of everything, with a left word the glider holds). Neither of
the last two halts (`stop_not_halts`; the glider by induction on the halting
time, as each step of the walk takes the machine at least one step).
`decided` is the theorem: a machine whose certificate passes `check` is
decided by `decide`, which simulates until the run halts, escapes or meets
the glider. The decider's proof term rests on `propext` and `Quot.sound`.
-/

namespace Utmost

namespace Walk

variable {m n : Nat} [NeZero n]

/-! ## Words -/

/-- The `i`-th cell of a word, blank beyond its end. -/
def cell (l : List (Fin n)) (i : Nat) : Fin n := l.getD i (blank n)

theorem cell_nil (i : Nat) : cell ([] : List (Fin n)) i = blank n := by simp [cell]

theorem cell_cons_zero (a : Fin n) (l : List (Fin n)) : cell (a :: l) 0 = a := by simp [cell]

theorem cell_cons_succ (a : Fin n) (l : List (Fin n)) (i : Nat) :
    cell (a :: l) (i + 1) = cell l i := by simp [cell]

theorem cell_tail (l : List (Fin n)) (i : Nat) : cell l.tail i = cell l (i + 1) := by
  cases l <;> simp [cell]

theorem headD_eq_cell (l : List (Fin n)) : l.headD (blank n) = cell l 0 := by
  cases l <;> simp [cell]

/-- `p` is a prefix of `w`, with blanks beyond the end of `w`. -/
def pre : List (Fin n) → List (Fin n) → Bool
  | [], _ => true
  | x :: p, w => decide (x = cell w 0) && pre p w.tail

theorem pre_take : ∀ (k : Nat) (p w : List (Fin n)), pre p w = true → pre (p.take k) w = true
  | 0, _, _, _ => by simp [pre]
  | _ + 1, [], _, _ => by simp [pre]
  | k + 1, x :: p, w, h => by
    simp only [pre, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.take_succ_cons, pre, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.1, pre_take k p w.tail h.2⟩

theorem pre_cons {x : Fin n} {p w : List (Fin n)} (h : pre p w = true) :
    pre (x :: p) (x :: w) = true := by
  simp [pre, cell_cons_zero, h]

/-- Equal up to blanks at the end. -/
def ez : List (Fin n) → List (Fin n) → Bool
  | [], l => l.all fun x => decide (x = blank n)
  | a :: t, l => decide (a = cell l 0) && ez t l.tail

theorem ez_iff : ∀ (a b : List (Fin n)), ez a b = true ↔ ∀ i, cell a i = cell b i
  | [], b => by
    induction b with
    | nil => simp [ez]
    | cons y l ih =>
      simp only [ez, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
      constructor
      · rintro ⟨h1, h2⟩ i
        cases i with
        | zero => rw [cell_nil, cell_cons_zero, h1]
        | succ i => rw [cell_nil, cell_cons_succ]; exact (ih.1 h2 i)
      · intro h
        refine ⟨?_, ih.2 fun i => ?_⟩
        · have h0 := h 0
          rw [cell_nil, cell_cons_zero] at h0
          exact h0.symm
        · have hi := h (i + 1)
          rwa [cell_nil, cell_cons_succ] at hi
  | a :: t, b => by
    simp only [ez, Bool.and_eq_true, decide_eq_true_eq, ez_iff t b.tail]
    constructor
    · rintro ⟨h1, h2⟩ i
      cases i with
      | zero => rw [cell_cons_zero]; exact h1
      | succ i => rw [cell_cons_succ, h2 i, cell_tail]
    · intro h
      exact ⟨by rw [← h 0, cell_cons_zero], fun i => by rw [cell_tail, ← h (i + 1), cell_cons_succ]⟩

theorem ez_trans {a b c : List (Fin n)} (h1 : ez a b = true) (h2 : ez b c = true) :
    ez a c = true :=
  (ez_iff a c).2 fun i => ((ez_iff a b).1 h1 i).trans ((ez_iff b c).1 h2 i)

theorem ez_head {a b : List (Fin n)} (h : ez a b = true) : cell a 0 = cell b 0 :=
  (ez_iff a b).1 h 0

theorem ez_tail {a b : List (Fin n)} (h : ez a b = true) : ez a.tail b.tail = true :=
  (ez_iff _ _).2 fun i => by rw [cell_tail, cell_tail]; exact (ez_iff a b).1 h (i + 1)

theorem ez_cons (x : Fin n) {a b : List (Fin n)} (h : ez a b = true) :
    ez (x :: a) (x :: b) = true :=
  (ez_iff _ _).2 fun i => by
    cases i with
    | zero => rw [cell_cons_zero, cell_cons_zero]
    | succ i => rw [cell_cons_succ, cell_cons_succ]; exact (ez_iff a b).1 h i

theorem ez_refl (a : List (Fin n)) : ez a a = true := (ez_iff a a).2 fun _ => rfl

theorem pre_ez : ∀ (p : List (Fin n)) {a b : List (Fin n)}, ez a b = true → pre p a = pre p b
  | [], _, _, _ => rfl
  | x :: p, a, b, h => by
    simp only [pre]
    rw [ez_head h, pre_ez p (ez_tail h)]

/-- Blank from the start on. -/
theorem ez_nil {l : List (Fin n)} (h : ez [] l = true) : ∀ i, cell l i = blank n := fun i =>
  ((ez_iff [] l).1 h i).symm.trans (cell_nil i)

theorem ez_nil_tail {l : List (Fin n)} (h : ez [] l = true) : ez [] l.tail = true :=
  ez_tail (a := []) h

/-! ## Search trees -/

/-- A binary tree with a number at each node. Lookups take the numbers for a
    search tree; nothing checks that they are one, since a lookup that goes
    astray finds nothing, and the check that needed it fails. -/
inductive BT (α : Type) where
  | leaf
  | node (l : BT α) (k : Nat) (a : α) (r : BT α)

namespace BT

def find? {α : Type} : BT α → Nat → Option α
  | .leaf, _ => none
  | .node l k a r, key =>
    cond (Nat.beq key k) (some a) (cond (Nat.ble key k) (l.find? key) (r.find? key))

def toList {α : Type} : BT α → List α
  | .leaf => []
  | .node l _ a r => l.toList ++ a :: r.toList

theorem find?_mem {α : Type} : ∀ (t : BT α) (key : Nat) (a : α), t.find? key = some a →
    a ∈ t.toList
  | .leaf, _, _, h => by simp [find?] at h
  | .node l k b r, key, a, h => by
    simp only [find?] at h
    cases hb : Nat.beq key k <;> cases hl : Nat.ble key k <;>
      simp only [hb, hl, cond_true, cond_false, Option.some.injEq] at h
    · simp [toList, find?_mem r key a h]
    · simp [toList, find?_mem l key a h]
    · simp [toList, h]
    · simp [toList, h]

end BT

/-- A number for a state and a word, different for different pairs. The
    search trees of a certificate are numbered by it. -/
def code (q : Fin m) (p : List (Fin n)) : Nat :=
  p.foldr (fun x acc => acc * (n + 1) + x.val + 1) 0 * m + q.val

/-! ## Certificates -/

/-- How a visit comes back: halted (`none`), or in a state with the first
    cells of the word it leaves. -/
abbrev Outcome (m n : Nat) := Option (Fin m × List (Fin n))

/-- A number for an outcome, different for different outcomes. -/
def ocode : Outcome m n → Nat
  | none => 0
  | some (r, p) => code r p + 1

/-- Outcomes, each at its `ocode`. -/
abbrev Outs (m n : Nat) := BT (Outcome m n)

/-- `o` is in `t`, at its code. -/
def memO (o : Outcome m n) (t : Outs m n) : Bool :=
  match t.find? (ocode o) with
  | some o' => decide (o' = o)
  | none => false

omit [NeZero n] in
theorem memO_spec {o : Outcome m n} {t : Outs m n} (h : memO o t = true) : o ∈ t.toList := by
  unfold memO at h
  split at h
  · rename_i o' ho
    simp only [decide_eq_true_eq] at h
    exact h ▸ BT.find?_mem _ _ _ ho
  · exact absurd h Bool.false_ne_true

/-- Keys, each a state and the first cells of a word, with their outcomes,
    at the key's `code`. -/
abbrev Table (m n : Nat) := BT (Fin m × List (Fin n) × Outs m n)

/-- The outcomes the table gives at a key's code. -/
def get (S : Table m n) (q : Fin m) (p : List (Fin n)) : Outs m n :=
  match S.find? (code q p) with
  | some e => e.2.2
  | none => .leaf

/-- The key is in the table, at its code. -/
def has (S : Table m n) (q : Fin m) (p : List (Fin n)) : Bool :=
  match S.find? (code q p) with
  | some e => decide (e.1 = q) && decide (e.2.1 = p)
  | none => false

/-- The first cell of a word with prefix `p`, with the prefix of the rest:
    every symbol if nothing is known. -/
def heads : List (Fin n) → List (Fin n × List (Fin n))
  | [] => (List.finRange n).map fun x => (x, [])
  | x :: r => [(x, r)]

theorem heads_spec {p : List (Fin n)} {x : Fin n} {v : List (Fin n)}
    (h : pre p (x :: v) = true) : ∃ rest, (x, rest) ∈ heads p ∧ pre rest v = true := by
  cases p with
  | nil => exact ⟨[], by simp [heads, List.mem_finRange], rfl⟩
  | cons y p =>
    simp only [pre, Bool.and_eq_true, decide_eq_true_eq, cell_cons_zero, List.tail_cons] at h
    obtain ⟨rfl, h2⟩ := h
    exact ⟨p, by simp [heads], h2⟩

/-- A certificate for a machine whose visits go to the left, or with
    `mirror`, for its mirror image. -/
structure Cert (m n : Nat) where
  mirror : Bool
  /-- The number of cells the table keeps. -/
  K : Nat
  /-- States whose moves on blanks go left for ever. -/
  esc : List (Fin m)
  /-- Translated cyclers: a state, the cells right of the head (nearest
      first), and the steps until the pattern comes round again. -/
  tcs : List (Fin m × List (Fin n) × Nat)
  /-- The fuel of the simulated visits on tails. -/
  bfuel : Nat
  /-- Words with blanks beyond them: the blank word, and every word a visit
      on one of them leaves. -/
  tails : List (List (Fin n))
  /-- How visits end, by key. -/
  table : Table m n
  /-- Arrivals over blanks, a state and a prefix of the left word, that the
      walk never leaves. -/
  glider : BT (Fin m × List (Fin n))
  /-- The other walk nodes, each with its depth. -/
  nodes : BT (Fin m × List (Fin n) × Nat)

variable (M : TM m n) (c : Cert m n)

/-- `r` is entered by a move to the right. -/
def entR (r : Fin m) : Bool :=
  (List.finRange m).any fun q => (List.finRange n).any fun x =>
    match M.trans q x with
    | .step _ .R r' => decide (r' = r)
    | _ => false

/-- `r` is entered by a move to the left. -/
def entL (r : Fin m) : Bool :=
  (List.finRange m).any fun q => (List.finRange n).any fun x =>
    match M.trans q x with
    | .step _ .L r' => decide (r' = r)
    | _ => false

omit [NeZero n] in
theorem entR_of {M : TM m n} {q : Fin m} {x w : Fin n} {r : Fin m}
    (h : M.trans q x = .step w .R r) : entR M r = true := by
  simp only [entR, List.any_eq_true]
  exact ⟨q, List.mem_finRange q, x, List.mem_finRange x, by rw [h]; simp⟩

omit [NeZero n] in
theorem entL_of {M : TM m n} {q : Fin m} {x w : Fin n} {r : Fin m}
    (h : M.trans q x = .step w .L r) : entL M r = true := by
  simp only [entL, List.any_eq_true]
  exact ⟨q, List.mem_finRange q, x, List.mem_finRange x, by rw [h]; simp⟩

/-- The abstract cell process: how a visit in state `q` onto a cell holding
    `x`, with a word below whose prefix is `p`, comes back, given the
    outcomes the table holds for the visits it makes one cell further on. -/
def proc : Nat → Fin m → Fin n → List (Fin n) → List (Outcome m n)
  | 0, _, _, _ => []
  | f + 1, q, x, p =>
    match M.trans q x with
    | .halt => [none]
    | .step w .R q2 => [some (q2, (w :: p).take c.K)]
    | .step w .L q2 => (get c.table q2 p).toList.flatMap fun o =>
        match o with
        | none => [none]
        | some (r, u) => proc f r w u

/-- The keys `proc` looks up are in the table. -/
def refs : Nat → Fin m → Fin n → List (Fin n) → Bool
  | 0, _, _, _ => false
  | f + 1, q, x, p =>
    match M.trans q x with
    | .step w .L q2 => has c.table q2 p && (get c.table q2 p).toList.all fun o =>
        match o with
        | none => true
        | some (r, u) => refs f r w u
    | _ => true

/-- A state whose moves on blanks go left for ever, on a blank, with
    nothing but blanks on its left. -/
def esc0B (q : Fin m) (t : Tape n) : Bool :=
  decide (q ∈ c.esc) && decide (t.head = blank n) && ez [] t.left

/-- A translated cycler: on a blank with nothing but blanks on its left, in
    a state of `tcs` with that entry's cells right of the head. -/
def tcB (q : Fin m) (t : Tape n) : Bool :=
  decide (t.head = blank n) && ez [] t.left && c.tcs.any fun e =>
    decide (e.1 = q) && decide (e.2.1.length ≤ t.right.length) && pre e.2.1 t.right

/-- An escape: either kind. -/
def escB (q : Fin m) (t : Tape n) : Bool := esc0B c q t || tcB c q t

/-- How a simulated visit ends. -/
inductive BRes (m n : Nat) where
  | halt
  | esc
  | back (r : Fin m) (w : List (Fin n))
  | fail

/-- A visit simulated with the cells between the head and the cell it
    started on held on the right: it comes back when it steps right off that
    cell. -/
def bsim : Nat → Fin m → Tape n → BRes m n
  | 0, _, _ => .fail
  | f + 1, q, t =>
    if escB c q t then .esc else
    match M.trans q t.head with
    | .halt => .halt
    | .step w .L q' => bsim f q' ⟨t.left.tail, t.left.headD (blank n), w :: t.right⟩
    | .step w .R q' =>
      match t.right with
      | [] => .back q' (w :: t.left)
      | b :: r => bsim f q' ⟨w :: t.left, b, r⟩

/-- `u` is a tail: equal up to blanks at the end to one of the list. -/
def inR (u : List (Fin n)) : Bool := c.tails.any fun t => ez t u

/-! ## The checks -/

/-- `f` steps from `q` on `t`; `none` on a halt or a step right off the end
    of `t.right`. -/
def tsim : Nat → Fin m → Tape n → Option (Fin m × Tape n)
  | 0, q, t => some (q, t)
  | f + 1, q, t =>
    match M.trans q t.head with
    | .halt => none
    | .step w .L q' => tsim f q' ⟨t.left.tail, t.left.headD (blank n), w :: t.right⟩
    | .step w .R q' =>
      match t.right with
      | [] => none
      | b :: r => tsim f q' ⟨w :: t.left, b, r⟩

/-- Each translated cycler, run from a blank with blanks on its left and its
    cells on its right, comes round to one after at least one step. -/
def tcOK : Bool :=
  c.tcs.all fun e => decide (0 < e.2.2) &&
    match tsim M e.2.2 e.1 ⟨[], blank n, e.2.1⟩ with
    | some (q', t') => tcB c q' t'
    | none => false

def escOK : Bool :=
  (c.esc.all fun q =>
    match M.trans q (blank n) with
    | .step _ .L q' => decide (q' ∈ c.esc)
    | _ => false) && tcOK M c

/-- Every cell process, read through the table from the empty prefix, ends
    within the fuel. A sub-visit comes back only in a way the table holds
    (partial correctness), so this bounds every real cell process; it is the
    acyclicity of the visits' and the walk's cell processes in one check. -/
def procOK : Bool :=
  (List.finRange m).all fun q => (List.finRange n).all fun x => refs M c (m * n + 1) q x []

/-- The visit from `q` on the tail `t`: it ends, a come-back leaves a tail,
    and the table covers how it ends at every key that is a prefix of `t`. -/
def tailAt (q : Fin m) (t : List (Fin n)) : Bool :=
  match bsim M c c.bfuel q ⟨t.tail, cell t 0, []⟩ with
  | .fail => false
  | .esc => true
  | .halt => c.table.toList.all fun e =>
      !(decide (e.1 = q) && pre e.2.1 t) || memO none (get c.table q e.2.1)
  | .back r w => inR c w && c.table.toList.all fun e =>
      !(decide (e.1 = q) && pre e.2.1 t) || (get c.table q e.2.1).toList.any fun o =>
        match o with
        | some (r', v) => decide (r' = r) && pre v w
        | none => false

def tailOK : Bool :=
  inR c [] && c.tails.all fun t => (List.finRange m).all fun q => !entL M q || tailAt M c q t

/-- A key is closed: the keys it looks up are in the table, and its outcomes
    contain what the cell process computes from theirs. -/
def keyOK (q : Fin m) (p : List (Fin n)) : Bool :=
  (heads p).all fun xr => refs M c (m * n + 1) q xr.1 xr.2 &&
    (proc M c (m * n + 1) q xr.1 xr.2).all fun o => memO o (get c.table q p)

def tableOK : Bool := c.table.toList.all fun e => keyOK M c e.1 e.2.1

def inG (q : Fin m) (p : List (Fin n)) : Bool :=
  match c.glider.find? (code q p) with
  | some g => decide (g.1 = q) && decide (g.2 = p)
  | none => false

/-- From the glider, the walk over blanks neither halts nor leaves it. -/
def gliderOK : Bool :=
  c.glider.toList.all fun g => refs M c (m * n + 1) g.1 (blank n) g.2 &&
    (proc M c (m * n + 1) g.1 (blank n) g.2).all fun o =>
      match o with
      | none => false
      | some (r, u) => inG c r u

/-- The depth of a walk node. -/
def nodeAt (q : Fin m) (p : List (Fin n)) : Option Nat :=
  match c.nodes.find? (code q p) with
  | some e => cond (decide (e.1 = q) && decide (e.2.1 = p)) (some e.2.2) none
  | none => none

/-- In the glider, or a walk node of depth below `d`. -/
def below (q : Fin m) (p : List (Fin n)) (d : Nat) : Bool :=
  inG c q p || match nodeAt c q p with
    | some d' => decide (d' < d)
    | none => false

/-- Each walk node goes to the glider or to nodes of smaller depth. -/
def nodesOK : Bool :=
  c.nodes.toList.all fun e => refs M c (m * n + 1) e.1 (blank n) e.2.1 &&
    (proc M c (m * n + 1) e.1 (blank n) e.2.1).all fun o =>
      match o with
      | none => true
      | some (r, u) => below c r u e.2.2

/-- The walk over blanks starts at a node: the empty prefix, in every state
    a move to the right enters. -/
def startOK : Bool :=
  (List.finRange m).all fun q => !entR M q || inG c q [] || (nodeAt c q []).isSome

def checkL : Bool :=
  escOK M c && procOK M c && tailOK M c && tableOK M c && gliderOK M c && nodesOK M c &&
    startOK M c

/-! ## The closed set -/

/-- The glider: the head on the blank past the right end, in a state and
    with a left word that the glider holds. -/
def glideB (q : Fin m) (t : Tape n) : Bool :=
  decide (t.head = blank n) && decide (t.right = []) &&
    c.glider.toList.any fun g => decide (g.1 = q) && pre g.2 t.left

def stopB (q : Fin m) (t : Tape n) : Bool := escB c q t || glideB c q t

/-! ## Steps -/

variable {M c}

theorem step_left {q q' : Fin m} {x w : Fin n} (h : M.trans q x = .step w .L q')
    (l r : List (Fin n)) :
    step M (.running q ⟨l, x, r⟩) = .running q' (Tape.atL l (w :: r)) := by
  cases l <;> simp [step, h, Tape.move, Tape.moveLeft, Tape.atL]

theorem step_right {q q' : Fin m} {x w : Fin n} (h : M.trans q x = .step w .R q')
    (l r : List (Fin n)) :
    step M (.running q ⟨l, x, r⟩) = .running q' (Tape.atR (w :: l) r) := by
  cases r <;> simp [step, h, Tape.move, Tape.moveRight, Tape.atR]

theorem step_halt {q : Fin m} {x : Fin n} (h : M.trans q x = .halt) (l r : List (Fin n)) :
    step M (.running q ⟨l, x, r⟩) = .halted ⟨l, x, r⟩ := by
  simp [step, h]

/-! ## Escapes -/

theorem esc0_not_halts (hesc : escOK M c = true) (q : Fin m) (t : Tape n)
    (h : esc0B c q t = true) : ¬ Halts M (.running q t) := by
  simp only [escOK, Bool.and_eq_true] at hesc
  refine not_halts_of_invariant M (fun s => ∃ q t, s = .running q t ∧ esc0B c q t = true)
    ?_ ?_ _ ⟨q, t, rfl, h⟩
  · rintro _ ⟨q, ⟨l, x, r⟩, rfl, h⟩
    simp only [esc0B, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hq, rfl⟩, hl⟩ := h
    have he := List.all_eq_true.mp hesc.1 q hq
    cases hT : M.trans q (blank n) with
    | halt => rw [hT] at he; exact absurd he Bool.false_ne_true
    | step w d q' =>
      cases d with
      | R => rw [hT] at he; exact absurd he Bool.false_ne_true
      | L =>
        rw [hT] at he
        refine ⟨q', _, step_left hT l r, ?_⟩
        simp only [esc0B, Bool.and_eq_true, decide_eq_true_eq] at he ⊢
        refine ⟨⟨he, ?_⟩, ez_nil_tail hl⟩
        show l.headD (blank n) = blank n
        rw [headD_eq_cell]
        exact ez_nil hl 0
  · rintro _ ⟨q, t, rfl, -⟩
    rfl

theorem pre_append : ∀ (p w R : List (Fin n)), pre p w = true → p.length ≤ w.length →
    pre p (w ++ R) = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, h => absurd h (by simp)
  | x :: p, y :: w, R, h, hl => by
    simp only [pre, Bool.and_eq_true, decide_eq_true_eq, cell_cons_zero, List.tail_cons,
      List.cons_append] at h ⊢
    exact ⟨h.1, pre_append p w R h.2 (by simpa using hl)⟩

/-- `tcB` on the right of the head grown by `R`, and the left equal up to
    blanks at the end. -/
theorem tcB_ext {q : Fin m} {l l' rs : List (Fin n)} {y : Fin n} (R : List (Fin n))
    (hl : ez l l' = true) (h : tcB c q ⟨l, y, rs⟩ = true) : tcB c q ⟨l', y, rs ++ R⟩ = true := by
  simp only [tcB, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h ⊢
  obtain ⟨⟨hy, hl0⟩, e, he, ⟨rfl, hlen⟩, hpre⟩ := h
  refine ⟨⟨hy, ez_trans hl0 hl⟩, e, he, ⟨rfl, ?_⟩, pre_append _ _ _ hpre hlen⟩
  simp only [List.length_append]
  omega

/-- What `tsim` finds is the real run, with the right of the head extended
    by `R` and the left equal up to blanks at the end. -/
theorem tsim_spec : ∀ (f : Nat) (q : Fin m) (t : Tape n) (q' : Fin m) (t' : Tape n)
    (l' R : List (Fin n)), tsim M f q t = some (q', t') → ez t.left l' = true →
    ∃ l2, ez t'.left l2 = true ∧
      run M f (.running q ⟨l', t.head, t.right ++ R⟩) = .running q' ⟨l2, t'.head, t'.right ++ R⟩
  | 0, q, t, q', t', l', R, h, hl => by
    simp only [tsim, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨l', hl, rfl⟩
  | f + 1, q, ⟨l, x, rs⟩, q', t', l', R, h, hl => by
    simp only [tsim] at h
    cases hT : M.trans q x with
    | halt => rw [hT] at h; exact absurd h (by simp)
    | step w d q2 =>
      rw [hT] at h
      cases d with
      | L =>
        obtain ⟨l2, hl2, hr⟩ := tsim_spec f q2 ⟨l.tail, l.headD (blank n), w :: rs⟩ q' t'
          l'.tail R h (ez_tail hl)
        refine ⟨l2, hl2, ?_⟩
        have hh : l.headD (blank n) = l'.headD (blank n) := by
          rw [headD_eq_cell, headD_eq_cell, ez_head hl]
        show run M f (step M _) = _
        rw [step_left hT l' (rs ++ R)]
        simp only [Tape.atL, ← hh]
        exact hr
      | R =>
        cases rs with
        | nil => exact absurd h (by simp)
        | cons b r =>
          obtain ⟨l2, hl2, hr⟩ := tsim_spec f q2 ⟨w :: l, b, r⟩ q' t' (w :: l') R h
            (ez_cons w hl)
          refine ⟨l2, hl2, ?_⟩
          show run M f (step M _) = _
          rw [step_right hT l' (b :: r ++ R)]
          exact hr

theorem pre_split : ∀ (p w : List (Fin n)), pre p w = true → p.length ≤ w.length →
    w = p ++ w.drop p.length
  | [], w, _, _ => by simp
  | _ :: _, [], _, h => absurd h (by simp)
  | x :: p, y :: w, h, hl => by
    simp only [pre, Bool.and_eq_true, decide_eq_true_eq, cell_cons_zero, List.tail_cons] at h
    obtain ⟨rfl, h2⟩ := h
    have := pre_split p w h2 (by simpa using hl)
    simp only [List.length_cons, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) this

/-- A translated cycler never halts: by induction on the halting time, as
    each round takes at least one step and ends at another. -/
theorem tc_not_halts (hesc : escOK M c = true) :
    ∀ (k : Nat) (q : Fin m) (t : Tape n), tcB c q t = true →
      (run M k (.running q t)).isHalted = false := by
  intro k
  refine Nat.strongRecOn k ?_
  intro k ih q t h
  obtain ⟨l, x, rs⟩ := t
  have hok' := hesc
  simp only [escOK, tcOK, Bool.and_eq_true, List.all_eq_true] at hok'
  have h0 := h
  simp only [tcB, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h0
  obtain ⟨⟨rfl, hl0⟩, e, he, ⟨rfl, hlen⟩, hpre⟩ := h0
  have hok := hok'.2 e he
  simp only [decide_eq_true_eq] at hok
  obtain ⟨hpos, hok⟩ := hok
  cases hs : tsim M e.2.2 e.1 ⟨[], blank n, e.2.1⟩ with
  | none => rw [hs] at hok; exact absurd hok Bool.false_ne_true
  | some r =>
    obtain ⟨q', ⟨l', x', rs'⟩⟩ := r
    rw [hs] at hok
    obtain ⟨l2, hl2, hr⟩ := tsim_spec e.2.2 e.1 ⟨[], blank n, e.2.1⟩ q' ⟨l', x', rs'⟩ l
      (rs.drop e.2.1.length) hs hl0
    rw [← pre_split _ _ hpre hlen] at hr
    have htc := tcB_ext (rs.drop e.2.1.length) hl2 hok
    by_cases hk : k ≤ e.2.2
    · cases hh : (run M k (.running e.1 ⟨l, blank n, rs⟩)).isHalted with
      | false => rfl
      | true =>
        have := isHalted_run_mono M hk hh
        rw [hr] at this
        exact absurd this Bool.false_ne_true
    · obtain ⟨i, rfl⟩ : ∃ i, k = e.2.2 + i := ⟨k - e.2.2, by omega⟩
      rw [run_add, hr]
      exact ih i (by omega) q' _ htc

theorem esc_not_halts (hesc : escOK M c = true) (q : Fin m) (t : Tape n)
    (h : escB c q t = true) : ¬ Halts M (.running q t) := by
  simp only [escB, Bool.or_eq_true] at h
  rcases h with h | h
  · exact esc0_not_halts hesc q t h
  · rintro ⟨k, hk⟩
    rw [tc_not_halts hesc k q t h] at hk
    exact Bool.false_ne_true hk

/-! ## How a visit ends -/

variable (M c)

/-- How the run from `s`, a visit with `R` on its right, ends: it escapes;
    or it halts, and `H` holds; or it comes back onto `R`, in a state a move
    to the right enters, with a word of `k` cells and a tail on its left, and
    `B` holds of the state and the word. -/
def Lands (s : Config m n) (R : List (Fin n)) (k : Nat) (H : Prop)
    (B : Fin m → List (Fin n) → Prop) : Prop :=
  (∃ q' t', Reaches M s (.running q' t') ∧ escB c q' t' = true) ∨
  ((∃ t', Reaches M s (.halted t')) ∧ H) ∨
  (∃ r w u, Reaches M s (.running r (Tape.atR (w ++ u) R)) ∧ entR M r = true ∧
    w.length = k ∧ inR c u = true ∧ B r (w ++ u))

/-- The table covers a halt of the visit from `q` on `L`. -/
def CovH (q : Fin m) (L : List (Fin n)) : Prop :=
  ∀ p, has c.table q p = true → pre p L = true → none ∈ (get c.table q p).toList

/-- The table covers the visit from `q` on `L` coming back in `r` and
    leaving `L'`. -/
def CovB (q : Fin m) (L : List (Fin n)) (r : Fin m) (L' : List (Fin n)) : Prop :=
  ∀ p, has c.table q p = true → pre p L = true →
    ∃ p', some (r, p') ∈ (get c.table q p).toList ∧ pre p' L' = true

/-- The cell process covers a halt from `q` on `x` with `L` below. -/
def PH (f : Nat) (q : Fin m) (x : Fin n) (L : List (Fin n)) : Prop :=
  ∀ p, pre p L = true → refs M c f q x p = true → none ∈ proc M c f q x p

/-- The cell process covers coming back in `r` and leaving `L'`. -/
def PB (f : Nat) (q : Fin m) (x : Fin n) (L : List (Fin n)) (r : Fin m)
    (L' : List (Fin n)) : Prop :=
  ∀ p, pre p L = true → refs M c f q x p = true →
    ∃ p', some (r, p') ∈ proc M c f q x p ∧ pre p' L' = true

/-- Visits on `k` cells and a tail end, as the table says. -/
def Visit (k : Nat) : Prop :=
  ∀ q, entL M q = true → ∀ v u R, v.length = k → inR c u = true →
    Lands M c (.running q (Tape.atL (v ++ u) R)) R k (CovH c q (v ++ u)) (CovB c q (v ++ u))

variable {M c}

theorem Lands.pre {s s' : Config m n} {R : List (Fin n)} {k : Nat} {H : Prop}
    {B : Fin m → List (Fin n) → Prop} (h : Reaches M s s') (h' : Lands M c s' R k H B) :
    Lands M c s R k H B := by
  rcases h' with ⟨q', t', h1, h2⟩ | ⟨⟨t', h1⟩, h2⟩ | ⟨r, w, u, h1, h2⟩
  · exact Or.inl ⟨q', t', h.trans h1, h2⟩
  · exact Or.inr (Or.inl ⟨⟨t', h.trans h1⟩, h2⟩)
  · exact Or.inr (Or.inr ⟨r, w, u, h.trans h1, h2⟩)

theorem Lands.mono {s : Config m n} {R : List (Fin n)} {k : Nat} {H H' : Prop}
    {B B' : Fin m → List (Fin n) → Prop} (h : Lands M c s R k H B) (hH : H → H')
    (hB : ∀ r L, B r L → B' r L) : Lands M c s R k H' B' := by
  rcases h with h | ⟨h1, h2⟩ | ⟨r, w, u, h1, h2, h3, h4, h5⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h1, hH h2⟩)
  · exact Or.inr (Or.inr ⟨r, w, u, h1, h2, h3, h4, hB _ _ h5⟩)

/-! ## Cells -/

omit [NeZero n] in
theorem procOK_spec (h : procOK M c = true) (q : Fin m) (x : Fin n) :
    refs M c (m * n + 1) q x [] = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h q (List.mem_finRange q)) x (List.mem_finRange x)

/-- A visit onto a cell holding `x`, with `v` and a tail below, ends as the
    cell process says, given that the visits one cell further on do: by
    induction on the fuel of a `refs` that succeeds at a prefix of the word
    below. After a sub-visit the table holds how it came back, and `refs`
    goes on from there with one unit less. -/
theorem cell_lands {k : Nat} (hV : Visit M c k) :
    ∀ f q x v u R, (∃ p0, pre p0 (v ++ u) = true ∧ refs M c f q x p0 = true) →
      v.length = k → inR c u = true →
      Lands M c (.running q ⟨v ++ u, x, R⟩) R (k + 1) (PH M c f q x (v ++ u))
        (PB M c f q x (v ++ u))
  | 0, _, _, _, _, _, ⟨_, _, h⟩, _, _ => absurd h (by simp [refs])
  | f + 1, q, x, v, u, R, ⟨p0, hp0, hr0⟩, hv, hu => by
    cases hT : M.trans q x with
    | halt =>
      refine Or.inr (Or.inl ⟨⟨_, Reaches.of_step (step_halt hT _ _)⟩, fun p _ _ => ?_⟩)
      simp [proc, hT]
    | step w d q2 =>
      cases d with
      | R =>
        refine Or.inr (Or.inr ⟨q2, w :: v, u, Reaches.of_step (step_right hT _ _), entR_of hT,
          by simp [hv], hu, fun p hp _ => ⟨(w :: p).take c.K, by simp [proc, hT], ?_⟩⟩)
        exact pre_take _ _ _ (pre_cons hp)
      | L =>
        have s1 := Reaches.of_step (step_left (M := M) hT (v ++ u) R)
        rcases hV q2 (entL_of hT) v u (w :: R) hv hu with he | ⟨hh, hc⟩ |
            ⟨r, w', u', hr, hent, hlen, hu', hc⟩
        · exact Lands.pre s1 (Or.inl he)
        · refine Lands.pre s1 (Or.inr (Or.inl ⟨hh, fun p hp hrefs => ?_⟩))
          simp only [refs, hT, Bool.and_eq_true] at hrefs
          simp only [proc, hT, List.mem_flatMap]
          exact ⟨none, hc p hrefs.1 hp, List.mem_singleton_self _⟩
        · simp only [refs, hT, Bool.and_eq_true, List.all_eq_true] at hr0
          obtain ⟨p1, hm1, hp1⟩ := hc p0 hr0.1 hp0
          have ih := cell_lands hV f r w w' u' R ⟨p1, hp1, hr0.2 _ hm1⟩ hlen hu'
          refine Lands.pre (s1.trans hr) (Lands.mono ih ?_ ?_)
          · intro hph p hp hrefs
            simp only [refs, hT, Bool.and_eq_true, List.all_eq_true] at hrefs
            obtain ⟨p'', hm, hp''⟩ := hc p hrefs.1 hp
            simp only [proc, hT, List.mem_flatMap]
            exact ⟨some (r, p''), hm, hph p'' hp'' (hrefs.2 _ hm)⟩
          · intro r' L' hpb p hp hrefs
            simp only [refs, hT, Bool.and_eq_true, List.all_eq_true] at hrefs
            obtain ⟨p'', hm, hp''⟩ := hc p hrefs.1 hp
            obtain ⟨p', hm', hp'⟩ := hpb p'' hp'' (hrefs.2 _ hm)
            simp only [proc, hT, List.mem_flatMap]
            exact ⟨p', ⟨some (r, p''), hm, hm'⟩, hp'⟩

/-! ## Visits on tails -/

variable (M c)

/-- What a simulated visit's result says of the real run from `s`. -/
def BOK (s : Config m n) (R : List (Fin n)) : BRes m n → Prop
  | .fail => True
  | .esc => ∃ q' t', Reaches M s (.running q' t') ∧ escB c q' t' = true
  | .halt => ∃ t', Reaches M s (.halted t')
  | .back r w => ∃ w', ez w w' = true ∧ Reaches M s (.running r (Tape.atR w' R)) ∧
      entR M r = true

variable {M c}

theorem BOK.pre {s s' : Config m n} {R : List (Fin n)} {b : BRes m n} (h : Reaches M s s')
    (h' : BOK M c s' R b) : BOK M c s R b := by
  cases b with
  | fail => trivial
  | esc => obtain ⟨q', t', h1, h2⟩ := h'; exact ⟨q', t', h.trans h1, h2⟩
  | halt => obtain ⟨t', h1⟩ := h'; exact ⟨t', h.trans h1⟩
  | back r w => obtain ⟨w', h1, h2, h3⟩ := h'; exact ⟨w', h1, h.trans h2, h3⟩

/-- The simulation is the real run, with the right of the head extended by
    `R` and the left equal up to blanks at the end. -/
theorem bsim_spec : ∀ (f : Nat) (q : Fin m) (t : Tape n) (l' R : List (Fin n)),
    ez t.left l' = true → BOK M c (.running q ⟨l', t.head, t.right ++ R⟩) R (bsim M c f q t)
  | 0, _, _, _, _, _ => trivial
  | f + 1, q, ⟨l, x, rs⟩, l', R, hl => by
    simp only [bsim]
    by_cases he : escB c q ⟨l, x, rs⟩ = true
    · rw [if_pos he]
      refine ⟨q, _, Reaches.refl _ _, ?_⟩
      simp only [escB, Bool.or_eq_true] at he ⊢
      rcases he with he | he
      · left
        simp only [esc0B, Bool.and_eq_true, decide_eq_true_eq] at he ⊢
        exact ⟨he.1, ez_trans he.2 hl⟩
      · exact Or.inr (tcB_ext R hl he)
    · rw [if_neg he]
      cases hT : M.trans q x with
      | halt => exact ⟨_, Reaches.of_step (step_halt hT _ _)⟩
      | step w d q' =>
        cases d with
        | L =>
          have ih := bsim_spec f q' ⟨l.tail, l.headD (blank n), w :: rs⟩ l'.tail R (ez_tail hl)
          have hh : l.headD (blank n) = l'.headD (blank n) := by
            rw [headD_eq_cell, headD_eq_cell, ez_head hl]
          have e : (Config.running q' (Tape.atL l' (w :: (rs ++ R))) : Config m n) =
              .running q' ⟨l'.tail, l.headD (blank n), (w :: rs) ++ R⟩ := by
            simp only [Tape.atL, hh, List.cons_append]
          exact BOK.pre (Reaches.of_step ((step_left hT l' (rs ++ R)).trans e)) ih
        | R =>
          cases rs with
          | nil =>
            exact ⟨w :: l', ez_cons w hl, Reaches.of_step (step_right hT l' R), entR_of hT⟩
          | cons b r =>
            exact BOK.pre (Reaches.of_step (step_right hT l' (b :: (r ++ R))))
              (bsim_spec f q' ⟨w :: l, b, r⟩ (w :: l') R (ez_cons w hl))

theorem tailOK_spec (h : tailOK M c = true) : inR c [] = true ∧
    ∀ t ∈ c.tails, ∀ q, entL M q = true → tailAt M c q t = true := by
  simp only [tailOK, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, fun t ht q hq => ?_⟩
  have h2 := h.2 t ht q (List.mem_finRange q)
  simp only [hq, Bool.not_true, Bool.false_or] at h2
  exact h2

omit [NeZero n] in
theorem has_spec {S : Table m n} {q : Fin m} {p : List (Fin n)} (h : has S q p = true) :
    ∃ e ∈ S.toList, e.1 = q ∧ e.2.1 = p := by
  unfold has at h
  split at h
  · rename_i e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨e, BT.find?_mem _ _ _ he, h⟩
  · exact absurd h Bool.false_ne_true

/-- Visits on a tail end as the table says: by the kernel's simulation. -/
theorem tail_lands (h : tailOK M c = true) {q : Fin m} (hq : entL M q = true)
    {u : List (Fin n)} (hu : inR c u = true) (R : List (Fin n)) :
    Lands M c (.running q (Tape.atL u R)) R 0 (CovH c q u) (CovB c q u) := by
  simp only [inR, List.any_eq_true] at hu
  obtain ⟨t, ht, hez⟩ := hu
  have hat := (tailOK_spec h).2 t ht q hq
  have hspec := bsim_spec (M := M) (c := c) c.bfuel q ⟨t.tail, cell t 0, []⟩ u.tail R
    (ez_tail hez)
  have htape : Tape.atL u R = ⟨u.tail, cell t 0, [] ++ R⟩ := by
    simp only [Tape.atL, List.nil_append, headD_eq_cell, ez_head hez]
  rw [htape]
  unfold tailAt at hat
  generalize bsim M c c.bfuel q ⟨t.tail, cell t 0, []⟩ = b at hat hspec
  cases b with
  | fail => exact absurd hat Bool.false_ne_true
  | esc => exact Or.inl hspec
  | halt =>
    refine Or.inr (Or.inl ⟨hspec, fun p hp hpre => ?_⟩)
    obtain ⟨e, he, rfl, rfl⟩ := has_spec hp
    have h1 := List.all_eq_true.mp hat e he
    rw [← pre_ez e.2.1 hez] at hpre
    simp only [hpre, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at h1
    exact memO_spec h1
  | back r w =>
    obtain ⟨w', hw, hreach, hent⟩ := hspec
    simp only [Bool.and_eq_true] at hat
    refine Or.inr (Or.inr ⟨r, [], w', hreach, hent, rfl, ?_, fun p hp hpre => ?_⟩)
    · simp only [inR, List.any_eq_true] at hat ⊢
      obtain ⟨t2, ht2, h2⟩ := hat.1
      exact ⟨t2, ht2, ez_trans h2 hw⟩
    · obtain ⟨e, he, rfl, rfl⟩ := has_spec hp
      have h1 := List.all_eq_true.mp hat.2 e he
      rw [← pre_ez e.2.1 hez] at hpre
      simp only [hpre, decide_true, Bool.and_true, Bool.not_true, Bool.false_or,
        List.any_eq_true] at h1
      obtain ⟨o, ho, h2⟩ := h1
      cases o with
      | none => exact absurd h2 Bool.false_ne_true
      | some o =>
        obtain ⟨r', v⟩ := o
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        obtain ⟨rfl, h3⟩ := h2
        exact ⟨v, ho, (pre_ez v hw).symm.trans h3⟩

/-! ## Visits -/

theorem checkL_spec (h : checkL M c = true) : escOK M c = true ∧ procOK M c = true ∧
    tailOK M c = true ∧ tableOK M c = true ∧ gliderOK M c = true ∧ nodesOK M c = true ∧
    startOK M c = true := by
  simp only [checkL, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

omit [NeZero n] in
theorem key_of_has (h : tableOK M c = true) {q : Fin m} {p : List (Fin n)}
    (hh : has c.table q p = true) : keyOK M c q p = true := by
  obtain ⟨e, he, rfl, rfl⟩ := has_spec hh
  exact List.all_eq_true.mp h e he

/-- Every visit ends as the table says: by induction on the cells before
    the tail. -/
theorem visit (h : checkL M c = true) : ∀ k, Visit M c k
  | 0 => fun q hq v u R hv hu => by
    obtain rfl : v = [] := List.eq_nil_of_length_eq_zero hv
    exact tail_lands (checkL_spec h).2.2.1 hq hu R
  | k + 1 => fun q hq v u R hv hu => by
    obtain ⟨x, v', rfl⟩ : ∃ x v', v = x :: v' := by
      cases v with
      | nil => exact absurd hv (Nat.succ_ne_zero k).symm
      | cons x v' => exact ⟨x, v', rfl⟩
    have hs := checkL_spec h
    have hc := cell_lands (visit h k) (m * n + 1) q x v' u R
      ⟨[], rfl, procOK_spec hs.2.1 q x⟩ (Nat.succ.inj hv) hu
    refine Lands.mono hc (fun hph p hp hpre => ?_) (fun r L' hpb p hp hpre => ?_)
    · obtain ⟨rest, hmem, hrest⟩ := heads_spec hpre
      have hk := key_of_has hs.2.2.2.1 hp
      simp only [keyOK, List.all_eq_true, Bool.and_eq_true] at hk
      exact memO_spec ((hk _ hmem).2 _ (hph rest hrest (hk _ hmem).1))
    · obtain ⟨rest, hmem, hrest⟩ := heads_spec hpre
      have hk := key_of_has hs.2.2.2.1 hp
      simp only [keyOK, List.all_eq_true, Bool.and_eq_true] at hk
      obtain ⟨p', hm, hp'⟩ := hpb rest hrest (hk _ hmem).1
      exact ⟨p', memO_spec ((hk _ hmem).2 _ hm), hp'⟩

/-- A run onto any cell, with any word on its left, ends as the cell process
    says. -/
theorem cellAt (h : checkL M c = true) (q : Fin m) (x : Fin n) (L R : List (Fin n)) :
    Lands M c (.running q ⟨L, x, R⟩) R (L.length + 1) (PH M c (m * n + 1) q x L)
      (PB M c (m * n + 1) q x L) := by
  have hs := checkL_spec h
  have hc := cell_lands (visit h L.length) (m * n + 1) q x L [] R
    ⟨[], rfl, procOK_spec hs.2.1 q x⟩ rfl (tailOK_spec hs.2.2.1).1
  simp only [List.append_nil] at hc
  exact hc

/-! ## The walk -/

variable (M c)

/-- The run from `s` halts, escapes or meets the glider. -/
abbrev Settles (s : Config m n) : Prop := Rank.Reaches M (stopAt (stopB c)) s

variable {M c}

theorem settles_of_lands {s : Config m n} {R : List (Fin n)} {k : Nat} {H : Prop}
    {B : Fin m → List (Fin n) → Prop} (h : Lands M c s R k H B)
    (hb : ∀ r w u, entR M r = true → B r (w ++ u) →
      Settles M c (.running r (Tape.atR (w ++ u) R))) : Settles M c s := by
  rcases h with ⟨q', t', h1, h2⟩ | ⟨⟨t', h1⟩, -⟩ | ⟨r, w, u, h1, h2, -, -, h5⟩
  · exact Rank.reaches_of_reaches h1 ⟨0, by simp [stopAt, stopB, h2, run]⟩
  · exact reaches_stop_of_halts _ M s (h1.halts rfl)
  · exact Rank.reaches_of_reaches h1 (hb r w u h2 h5)

omit [NeZero n] in
theorem below_mono {q : Fin m} {p : List (Fin n)} {d d' : Nat} (h : below c q p d = true)
    (hd : d ≤ d') : below c q p d' = true := by
  unfold below at h ⊢
  cases hn : nodeAt c q p with
  | none => simpa [hn] using h
  | some e =>
    simp only [hn, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    exact h.imp_right fun h => Nat.lt_of_lt_of_le h hd

omit [NeZero n] in
theorem inG_spec {q : Fin m} {p : List (Fin n)} (h : inG c q p = true) :
    ∃ g ∈ c.glider.toList, g.1 = q ∧ g.2 = p := by
  unfold inG at h
  split at h
  · rename_i g hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨g, BT.find?_mem _ _ _ hg, h⟩
  · exact absurd h Bool.false_ne_true

omit [NeZero n] in
theorem nodeAt_spec {q : Fin m} {p : List (Fin n)} {d : Nat} (h : nodeAt c q p = some d) :
    ∃ e ∈ c.nodes.toList, e.1 = q ∧ e.2.1 = p ∧ e.2.2 = d := by
  unfold nodeAt at h
  split at h
  · rename_i e he
    cases hb : (decide (e.1 = q) && decide (e.2.1 = p)) <;> rw [hb] at h
    · exact absurd h (by simp)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      simp only [cond_true, Option.some.injEq] at h
      exact ⟨e, BT.find?_mem _ _ _ he, hb.1, hb.2, h⟩
  · exact absurd h (by simp)

theorem glide_settles {q : Fin m} {p L : List (Fin n)} (hg : inG c q p = true)
    (hp : pre p L = true) : Settles M c (.running q ⟨L, blank n, []⟩) := by
  refine ⟨0, ?_⟩
  obtain ⟨g, hgm, rfl, rfl⟩ := inG_spec hg
  show stopB c g.1 ⟨L, blank n, []⟩ = true
  simp only [stopB, glideB, Bool.or_eq_true, Bool.and_eq_true, decide_true, true_and,
    List.any_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨g, hgm, rfl, hp⟩

/-- Over blanks the walk meets the glider, or halts or escapes, within the
    depth of the node it starts at: by induction on the depth. -/
theorem walk_blank (h : checkL M c = true) : ∀ (d : Nat) (q : Fin m) (p L : List (Fin n)),
    below c q p d = true → pre p L = true → Settles M c (.running q ⟨L, blank n, []⟩)
  | d, q, p, L, hb, hp => by
    unfold below at hb
    cases hna : nodeAt c q p with
    | none =>
      simp only [hna, Bool.or_false] at hb
      exact glide_settles hb hp
    | some d0 =>
    simp only [hna, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with hg | hd
    · exact glide_settles hg hp
    · obtain ⟨e, he, rfl, rfl, rfl⟩ := nodeAt_spec hna
      cases d with
      | zero => exact absurd hd (Nat.not_lt_zero _)
      | succ d =>
        have hn := List.all_eq_true.mp (checkL_spec h).2.2.2.2.2.1 e he
        simp only [Bool.and_eq_true, List.all_eq_true] at hn
        refine settles_of_lands (cellAt h e.1 (blank n) L []) fun r w u _ hpb => ?_
        obtain ⟨p', hm, hp'⟩ := hpb e.2.1 hp hn.1
        have hbl : below c r p' e.2.2 = true := hn.2 _ hm
        exact walk_blank h d r p' (w ++ u) (below_mono hbl (Nat.le_of_lt_succ hd)) hp'

/-- A head that has just stepped right onto the first cell of `R` halts,
    escapes or meets the glider: by induction on `R`. -/
theorem arrive (h : checkL M c = true) : ∀ (R : List (Fin n)) (q : Fin m) (L : List (Fin n)),
    entR M q = true → Settles M c (.running q (Tape.atR L R))
  | [], q, L, hq => by
    have hs := List.all_eq_true.mp (checkL_spec h).2.2.2.2.2.2 q (List.mem_finRange q)
    simp only [hq, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hs
    rcases hs with hg | hn
    · exact walk_blank h 0 q [] L (by simp [below, hg]) rfl
    · cases hna : nodeAt c q [] with
      | none => rw [hna] at hn; exact absurd hn (by simp)
      | some d0 =>
        refine walk_blank h (d0 + 1) q [] L ?_ rfl
        simp [below, hna]
  | x :: R, q, L, _ =>
    settles_of_lands (cellAt h q x L R) fun r w u hr _ => arrive h R r (w ++ u) hr

/-- Every run halts, escapes or meets the glider. -/
theorem settles (h : checkL M c = true) : ∀ s : Config m n, Settles M c s
  | .halted _ => ⟨0, rfl⟩
  | .running q ⟨L, x, R⟩ =>
    settles_of_lands (cellAt h q x L R) fun r w u hr _ => arrive h R r (w ++ u) hr

/-! ## Nothing in the glider halts -/

theorem glider_runs (h : checkL M c = true) : ∀ (T : Nat) (q : Fin m) (L : List (Fin n)),
    (c.glider.toList.any fun g => decide (g.1 = q) && pre g.2 L) = true →
    (run M T (.running q ⟨L, blank n, []⟩)).isHalted = false := by
  intro T
  induction T using Nat.strongRecOn with
  | _ T ih =>
    intro q L hg
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨g, hgm, rfl, hp⟩ := hg
    have hs := checkL_spec h
    have hgl := List.all_eq_true.mp hs.2.2.2.2.1 g hgm
    simp only [Bool.and_eq_true, List.all_eq_true] at hgl
    cases hT : (run M T (.running g.1 ⟨L, blank n, []⟩)).isHalted with
    | false => rfl
    | true =>
      exfalso
      rcases cellAt h g.1 (blank n) L [] with ⟨q', t', ⟨j, hj⟩, he⟩ | ⟨-, hph⟩ |
          ⟨r, w, u, ⟨j, hj⟩, -, hlen, -, hpb⟩
      · by_cases hjT : T ≤ j
        · have := isHalted_run_mono M hjT hT
          rw [hj] at this
          exact Bool.false_ne_true this
        · obtain ⟨i, rfl⟩ : ∃ i, T = j + i := ⟨T - j, by omega⟩
          rw [run_add, hj] at hT
          exact esc_not_halts hs.1 q' t' he ⟨i, hT⟩
      · have := hgl.2 _ (hph g.2 hp hgl.1)
        exact Bool.false_ne_true this
      · obtain ⟨p', hm, hp'⟩ := hpb g.2 hp hgl.1
        have hin := hgl.2 _ hm
        obtain ⟨g', hg', rfl, rfl⟩ := inG_spec hin
        have hj0 : j ≠ 0 := by
          rintro rfl
          simp only [run, Config.running.injEq, Tape.atR, Tape.mk.injEq] at hj
          have := congrArg List.length hj.2.1
          simp only [List.length_append] at this
          omega
        by_cases hjT : T < j
        · have := isHalted_run_mono M (Nat.le_of_lt hjT) hT
          rw [hj] at this
          exact Bool.false_ne_true this
        · obtain ⟨i, rfl⟩ : ∃ i, T = j + i := ⟨T - j, by omega⟩
          rw [run_add, hj] at hT
          have := ih i (by omega) g'.1 (w ++ u)
            (List.any_eq_true.mpr ⟨g', hg', by simp [hp']⟩)
          rw [show Tape.atR (w ++ u) [] = ⟨w ++ u, blank n, []⟩ from rfl, this] at hT
          exact Bool.false_ne_true hT

theorem stop_not_halts (h : checkL M c = true) (q : Fin m) (t : Tape n)
    (hs : stopB c q t = true) : ¬ HaltsFrom M q t := by
  simp only [stopB, Bool.or_eq_true] at hs
  rcases hs with he | hg
  · exact esc_not_halts (checkL_spec h).1 q t he
  · obtain ⟨L, x, R⟩ := t
    simp only [glideB, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨rfl, rfl⟩, hg⟩ := hg
    rintro ⟨k, hk⟩
    rw [glider_runs h k q L hg] at hk
    exact Bool.false_ne_true hk

/-! ## The decider -/

variable (M c)

/-- With the checks passed, simulate until the machine halts, escapes or
    meets the glider. -/
def decideL (h : checkL M c = true) : Fin m → Tape n → Bool :=
  decideByStop M (stopB c) (settles h)

variable {M c}

theorem decidedL (h : checkL M c = true) : MachineDecidedBy M (decideL M c h) :=
  machineDecidedBy_of_stop (stop_not_halts h) (settles h)

variable (M c)

/-- The checks, on the machine or on its mirror image. -/
def check : Bool := if c.mirror then checkL M.reflect c else checkL M c

/-- The decider of a certificate that passes its checks. -/
def decide (h : check M c = true) : Fin m → Tape n → Bool :=
  if hm : c.mirror = true then
    fun q t => decideL M.reflect c (by rw [check, if_pos hm] at h; exact h) q t.reflect
  else decideL M c (by rw [check, if_neg hm] at h; exact h)

variable {M c}

/-- A machine with a walk certificate that passes its checks is decided. -/
theorem decided (h : check M c = true) : MachineDecidedBy M (decide M c h) := by
  intro q t
  unfold decide
  by_cases hm : c.mirror = true
  · rw [dif_pos hm]
    exact (decidedL _ q t.reflect).trans (haltsFrom_reflect M q t)
  · rw [dif_neg hm]
    exact decidedL _ q t

end Walk

end Utmost
