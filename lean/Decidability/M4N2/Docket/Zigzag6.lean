import Utmost.Local

/-!
# `---0LB_1LC1RD_1LA1LC_1RB0RB` is decided

One of the eight "zigzag" machines that the `(4, 2)` docket left open
(`decidability/targets/4x2-docket.md`, "The zigzags"; the argument is in
`decidability/targets/4x2-zigzag6.md`). `A`: 0 halts, 1 → 0LB. `B`: 0 → 1LC,
1 → 1RD. `C`: 0 → 1LA, 1 → 1LC. `D`: 0 → 1RB, 1 → 0RB.

**The closed set** is the glider (`glider`): `B` on a blank with blanks on
its right and `0 1 1` the three cells on its left, nearest first. Seven steps
take it one cell further right with one more 1 behind it (`glider_return`),
so nothing in it halts.

**Visits to the left.** `A`, `C` and `B` on a 0 move left; `B` on a 1 and `D`
move right. A visit to the left runs from a step left onto a cell to the step
right off it, which comes in `B` or `D`, or to a halt. It follows three
mutually recursive equations on the word to the left, nearest cell first:
each reads the first cell and makes at most two visits one cell further left,
the second (from `A` on a 1) on the word the first one left (`stepAt` has
them in full). A visit that reaches the blank end halts (`visit_nil`), so one
that comes back has rewritten its word in place, and every visit halts or
comes back, by induction on the length of the word (`visit`).

**The walk.** A head that steps right onto a cell in `B` or `D` moves on to
the next cell after at most one visit to the left (`arrive`), and a start in
`A` or `C` is one visit from such a step. So every run halts or walks right
for ever. Over blanks the walk is a map `Phi` on the word to the left: `B`
writes a 1 and visits in `C`; back in `D` the 1 becomes a 0, back in `B` `D`
writes a second 1 on the next blank. `Phi (0 1 1 v) = 0 1 1 1 v` is the
glider.

**The table** bounds `Phi`. It abstracts the visits: a key is a state and the
first cells of a word (at most `K = 7`), and its outcomes are the states that
visits onto words with that prefix come back in, each with the first cells of
the word they leave. A halt needs no outcome. The kernel checks that each
key's outcomes contain what the equations compute from the outcomes of the
keys they look up, and that those keys are in the table (`table_check`).
The induction that shows every visit halts or comes back then shows that
the table covers how it comes back (`visit`). From the empty prefix, about
which nothing is known, the abstract `Phi` reaches the prefix `0 1 1` within
four steps on every branch (`table_ok`), so over blanks every run halts or
meets the glider within four steps of `Phi` (`phi_sound`). The table holds the 60 keys
that those four steps look up, with 210 outcomes;
`decidability/docket4x2/zigzag6lean.py` emits it. With fewer than seven
cells kept, the abstract `Phi` has a cycle.

`decider` simulates until the machine halts or meets the glider.
-/

namespace Decidability.M4N2.Docket.Zigzag6

open Utmost

-- utmost lean ---0LB_1LC1RD_1LA1LC_1RB0RB --name machine
/-- Standard-format TM (4, 2): `---0LB_1LC1RD_1LA1LC_1RB0RB` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

/-! ## States and symbols -/

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- The blank. -/
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1

theorem symbol_cases (x : Fin 2) : x = O ∨ x = I := by revert x; decide

theorem state_cases (q : Fin 4) : q = sA ∨ q = sB ∨ q = sC ∨ q = sD := by revert q; decide

/-! ## The table -/

/-- The states a visit to the left is entered in: those a move to the left
    enters. -/
inductive V where
  | A
  | B
  | C
  deriving DecidableEq, Repr

/-- The states a visit to the left comes back in: those a move to the right
    enters. -/
inductive Exit where
  | B
  | D
  deriving DecidableEq, Repr

def V.state : V → Fin 4
  | .A => sA
  | .B => sB
  | .C => sC

def Exit.state : Exit → Fin 4
  | .B => sB
  | .D => sD

/-- Cells nearest first, with blanks beyond the end. -/
abbrev Word := List (Fin 2)

/-- How a visit comes back: the state, and the first cells of the word it
    leaves. -/
abbrev Outcome := Exit × Word

/-- Keys, each a state and the first cells of a word, with their
    outcomes. -/
abbrev Table := List (V × Word × List Outcome)

/-- The number of cells the table keeps. -/
def K : Nat := 7

def trunc (v : Word) : Word := v.take K

/-- The outcomes of a key: none if the key is not in the table. -/
def get (S : Table) (q : V) (p : Word) : List Outcome :=
  match S.find? (fun e => decide (e.1 = q) && decide (e.2.1 = p)) with
  | some e => e.2.2
  | none => []

/-- Whether a key is in the table. -/
def has (S : Table) (q : V) (p : Word) : Bool :=
  S.any (fun e => decide (e.1 = q) && decide (e.2.1 = p))

/-- A visit that comes back onto a 1: back in `D`, `D` writes a 0 there and
    moves on in `B`; back in `B`, `B` keeps the 1 and moves on in `D`. -/
def Exit.flip : Exit → Exit
  | .D => .B
  | .B => .D

/-- The cell such a visit leaves behind. -/
def Exit.cell : Exit → Fin 2
  | .D => O
  | .B => I

def flipO (o : Outcome) : Outcome := (o.1.flip, trunc (o.1.cell :: o.2))

/-- The first cell of a word with prefix `p`, with the prefix of the rest:
    both symbols if nothing is known. -/
def heads : Word → List (Fin 2 × Word)
  | [] => [(O, []), (I, [])]
  | x :: r => [(x, r)]

/-- The visit equations on outcomes: how a visit in state `q` onto a word
    whose first cell is `x` and whose rest has prefix `rest` comes back, given
    the outcomes the table holds for the visits it makes one cell further
    left. `A` on a 0 halts. `A` on a 1 writes a 0 and visits in `B`; back in
    `D` it writes a 1 and moves on, back in `B` it writes a 1 and visits in
    `C` on the word the first visit left. `B` on a 1 moves on. `B` on a 0,
    and `C`, write a 1 and visit in `C`, or in `A` from `C` on a 0. -/
def stepAt (S : Table) : V → Fin 2 → Word → List Outcome
  | .A, x, rest => if x = O then [] else
      (get S .B rest).flatMap fun o =>
        if o.1 = .D then [(.B, trunc (I :: o.2))] else (get S .C o.2).map flipO
  | .B, x, rest => if x = O then (get S .C rest).map flipO else [(.D, trunc (I :: rest))]
  | .C, x, rest => (get S (if x = O then .A else .C) rest).map flipO

/-- The keys `stepAt` looks up. -/
def refsAt (S : Table) : V → Fin 2 → Word → List (V × Word)
  | .A, x, rest => if x = O then [] else
      (.B, rest) :: (get S .B rest).filterMap fun o =>
        if o.1 = .D then none else some (.C, o.2)
  | .B, x, rest => if x = O then [(.C, rest)] else []
  | .C, x, rest => [(if x = O then .A else .C, rest)]

def step (S : Table) (q : V) (p : Word) : List Outcome :=
  (heads p).flatMap fun xr => stepAt S q xr.1 xr.2

/-- A key is closed: the keys it looks up are in the table, and its outcomes
    contain what the equations compute from theirs. -/
def keyOK (S : Table) (q : V) (p : Word) : Bool :=
  (heads p).all (fun xr => (refsAt S q xr.1 xr.2).all fun k => has S k.1 k.2) &&
    (step S q p).all fun o => decide (o ∈ get S q p)

def check (S : Table) : Bool := S.all fun e => keyOK S e.1 e.2.1

/-- `Phi` on prefixes: `B` writes a 1 on the blank past the right end and
    visits in `C`; back in `D` the 1 becomes a 0, back in `B` `D` writes a
    second 1 on the next blank. -/
def phiAbs (S : Table) (p : Word) : List Word :=
  (get S .C p).map fun o => if o.1 = .D then trunc (O :: o.2) else trunc (I :: I :: o.2)

/-- A prefix that starts the glider. -/
def glide (p : Word) : Bool := decide (p.take 3 = [O, I, I])

/-- From every word with prefix `p`, `Phi` halts or reaches the glider within
    `k` steps. -/
def ok (S : Table) : Nat → Word → Bool
  | 0, p => glide p
  | k + 1, p => glide p || (has S .C p && (phiAbs S p).all (ok S k))

/-- Emitted by `decidability/docket4x2/zigzag6lean.py`: the keys that four
    steps of `Phi` from the empty prefix look up, and the least fixpoint of
    the visit equations on them. -/
def table : Table := [
  (.A, [], [(.B, [0, 1, 0, 1, 1, 1, 0]), (.B, [0, 1, 1, 1, 0, 1, 0]), (.B, [0, 1, 1, 1, 0, 1, 1]),
    (.B, [0, 1, 1, 1, 1]), (.B, [0, 1, 1, 1, 1, 0, 1]), (.B, [1, 1]), (.B, [1, 1, 0, 1, 0, 1, 0]),
    (.B, [1, 1, 0, 1, 0, 1, 1]), (.B, [1, 1, 0, 1, 1, 1]), (.B, [1, 1, 0, 1, 1, 1, 0])]),
  (.A, [1, 0], [(.B, [0, 1, 0, 1, 1, 1, 0]), (.B, [0, 1, 1, 1, 0, 1, 0]),
    (.B, [0, 1, 1, 1, 0, 1, 1]), (.B, [0, 1, 1, 1, 1]), (.B, [0, 1, 1, 1, 1, 0, 1]),
    (.B, [1, 1, 0, 1, 0, 1, 0]), (.B, [1, 1, 0, 1, 0, 1, 1]), (.B, [1, 1, 0, 1, 1, 1]),
    (.B, [1, 1, 0, 1, 1, 1, 0])]),
  (.A, [1, 1], [(.B, [1, 1])]),
  (.A, [1, 1, 1], [(.B, [1, 1, 1])]),
  (.A, [1, 0, 1, 0], [(.B, [1, 1, 0, 1, 0, 1, 0]), (.B, [1, 1, 0, 1, 0, 1, 1]),
    (.B, [1, 1, 0, 1, 1, 1]), (.B, [1, 1, 0, 1, 1, 1, 0])]),
  (.A, [1, 0, 1, 1], [(.B, [0, 1, 0, 1, 1, 1, 0]), (.B, [0, 1, 1, 1, 0, 1, 0]),
    (.B, [0, 1, 1, 1, 0, 1, 1]), (.B, [1, 1, 0, 1, 0, 1, 0]), (.B, [1, 1, 0, 1, 0, 1, 1])]),
  (.A, [1, 1, 1, 0], [(.B, [1, 1, 1, 0])]),
  (.A, [1, 0, 1, 1, 1], [(.B, [0, 1, 1, 1, 0, 1, 0]), (.B, [0, 1, 1, 1, 0, 1, 1]),
    (.B, [1, 1, 0, 1, 0, 1, 0]), (.B, [1, 1, 0, 1, 0, 1, 1])]),
  (.A, [1, 0, 1, 0, 1, 0], [(.B, [1, 1, 0, 1, 0, 1, 0]), (.B, [1, 1, 0, 1, 0, 1, 1]),
    (.B, [1, 1, 0, 1, 1, 1, 0])]),
  (.A, [1, 0, 1, 0, 1, 1], [(.B, [1, 1, 0, 1, 1, 1])]),
  (.A, [1, 0, 1, 1, 1, 0], [(.B, [1, 1, 0, 1, 0, 1, 0]), (.B, [1, 1, 0, 1, 0, 1, 1])]),
  (.A, [1, 0, 1, 1, 1, 1], [(.B, [0, 1, 1, 1, 0, 1, 0]), (.B, [0, 1, 1, 1, 0, 1, 1]),
    (.B, [1, 1, 0, 1, 0, 1, 0])]),
  (.A, [1, 1, 1, 0, 1, 0], [(.B, [1, 1, 1, 0, 1, 0])]),
  (.A, [1, 1, 1, 0, 1, 1], [(.B, [1, 1, 1, 0, 1, 1])]),
  (.B, [], [(.B, [0, 1, 0, 1, 0, 1, 0]), (.B, [0, 1, 0, 1, 0, 1, 1]), (.B, [0, 1, 0, 1, 1, 1]),
    (.B, [0, 1, 0, 1, 1, 1, 0]), (.B, [0, 1, 0, 1, 1, 1, 1]), (.B, [0, 1, 1, 1]),
    (.B, [0, 1, 1, 1, 0, 1, 0]), (.B, [0, 1, 1, 1, 0, 1, 1]), (.D, [1]),
    (.D, [1, 0, 1, 0, 1, 0, 1]), (.D, [1, 0, 1, 0, 1, 1, 1]), (.D, [1, 0, 1, 1, 1]),
    (.D, [1, 0, 1, 1, 1, 0, 1])]),
  (.B, [0], [(.B, [0, 1, 0, 1, 0, 1, 0]), (.B, [0, 1, 0, 1, 0, 1, 1]), (.B, [0, 1, 0, 1, 1, 1]),
    (.B, [0, 1, 0, 1, 1, 1, 0]), (.B, [0, 1, 0, 1, 1, 1, 1]), (.B, [0, 1, 1, 1]),
    (.B, [0, 1, 1, 1, 0, 1, 0]), (.B, [0, 1, 1, 1, 0, 1, 1]), (.D, [1, 0, 1, 0, 1, 0, 1]),
    (.D, [1, 0, 1, 0, 1, 1, 1]), (.D, [1, 0, 1, 1, 1]), (.D, [1, 0, 1, 1, 1, 0, 1])]),
  (.B, [1], [(.D, [1])]),
  (.B, [1, 1], [(.D, [1, 1])]),
  (.B, [0, 1, 0], [(.D, [1, 0, 1, 0, 1, 0, 1]), (.D, [1, 0, 1, 0, 1, 1, 1]),
    (.D, [1, 0, 1, 1, 1]), (.D, [1, 0, 1, 1, 1, 0, 1])]),
  (.B, [0, 1, 1], [(.B, [0, 1, 0, 1, 0, 1, 0]), (.B, [0, 1, 0, 1, 0, 1, 1]),
    (.B, [0, 1, 0, 1, 1, 1]), (.B, [0, 1, 0, 1, 1, 1, 0]), (.D, [1, 0, 1, 0, 1, 0, 1]),
    (.D, [1, 0, 1, 0, 1, 1, 1])]),
  (.B, [1, 1, 0], [(.D, [1, 1, 0])]),
  (.B, [0, 1, 1, 1], [(.B, [0, 1, 0, 1, 0, 1, 0]), (.B, [0, 1, 0, 1, 0, 1, 1]),
    (.D, [1, 0, 1, 0, 1, 0, 1]), (.D, [1, 0, 1, 0, 1, 1, 1])]),
  (.B, [0, 1, 0, 1, 0], [(.D, [1, 0, 1, 0, 1, 0, 1]), (.D, [1, 0, 1, 0, 1, 1, 1]),
    (.D, [1, 0, 1, 1, 1, 0, 1])]),
  (.B, [0, 1, 0, 1, 1], [(.D, [1, 0, 1, 1, 1])]),
  (.B, [0, 1, 1, 1, 0], [(.D, [1, 0, 1, 0, 1, 0, 1]), (.D, [1, 0, 1, 0, 1, 1, 1])]),
  (.B, [0, 1, 1, 1, 1], [(.B, [0, 1, 0, 1, 0, 1, 0]), (.B, [0, 1, 0, 1, 0, 1, 1]),
    (.D, [1, 0, 1, 0, 1, 0, 1])]),
  (.B, [1, 1, 0, 1, 0], [(.D, [1, 1, 0, 1, 0])]),
  (.B, [1, 1, 0, 1, 1], [(.D, [1, 1, 0, 1, 1])]),
  (.C, [], [(.B, [0, 1, 0, 1, 0, 1, 0]), (.B, [0, 1, 0, 1, 0, 1, 1]), (.B, [0, 1, 0, 1, 1, 1]),
    (.B, [0, 1, 0, 1, 1, 1, 0]), (.B, [0, 1, 0, 1, 1, 1, 1]), (.B, [0, 1, 1, 1]),
    (.B, [0, 1, 1, 1, 0, 1, 0]), (.B, [0, 1, 1, 1, 0, 1, 1]), (.D, [1, 0, 1, 0, 1, 0, 1]),
    (.D, [1, 0, 1, 0, 1, 1, 1]), (.D, [1, 0, 1, 1, 1]), (.D, [1, 0, 1, 1, 1, 0, 1]),
    (.D, [1, 0, 1, 1, 1, 1]), (.D, [1, 0, 1, 1, 1, 1, 0]), (.D, [1, 1, 1]),
    (.D, [1, 1, 1, 0, 1, 0, 1]), (.D, [1, 1, 1, 0, 1, 1, 1])]),
  (.C, [0], [(.D, [1, 0, 1, 0, 1, 1, 1]), (.D, [1, 0, 1, 1, 1, 0, 1]), (.D, [1, 0, 1, 1, 1, 1]),
    (.D, [1, 0, 1, 1, 1, 1, 0]), (.D, [1, 1, 1]), (.D, [1, 1, 1, 0, 1, 0, 1]),
    (.D, [1, 1, 1, 0, 1, 1, 1])]),
  (.C, [1], [(.B, [0, 1, 0, 1, 0, 1, 0]), (.B, [0, 1, 0, 1, 0, 1, 1]), (.B, [0, 1, 0, 1, 1, 1]),
    (.B, [0, 1, 0, 1, 1, 1, 0]), (.B, [0, 1, 0, 1, 1, 1, 1]), (.B, [0, 1, 1, 1]),
    (.B, [0, 1, 1, 1, 0, 1, 0]), (.B, [0, 1, 1, 1, 0, 1, 1]), (.D, [1, 0, 1, 0, 1, 0, 1]),
    (.D, [1, 0, 1, 0, 1, 1, 1]), (.D, [1, 0, 1, 1, 1]), (.D, [1, 0, 1, 1, 1, 0, 1])]),
  (.C, [1, 0], [(.B, [0, 1, 0, 1, 0, 1, 1]), (.B, [0, 1, 0, 1, 1, 1, 0]),
    (.B, [0, 1, 0, 1, 1, 1, 1]), (.B, [0, 1, 1, 1]), (.B, [0, 1, 1, 1, 0, 1, 0]),
    (.B, [0, 1, 1, 1, 0, 1, 1])]),
  (.C, [1, 1], [(.B, [0, 1, 0, 1, 0, 1, 0]), (.B, [0, 1, 0, 1, 0, 1, 1]),
    (.B, [0, 1, 0, 1, 1, 1]), (.B, [0, 1, 0, 1, 1, 1, 0]), (.D, [1, 0, 1, 0, 1, 0, 1]),
    (.D, [1, 0, 1, 0, 1, 1, 1]), (.D, [1, 0, 1, 1, 1]), (.D, [1, 0, 1, 1, 1, 0, 1])]),
  (.C, [0, 1, 0], [(.D, [1, 0, 1, 0, 1, 1, 1]), (.D, [1, 0, 1, 1, 1, 0, 1]),
    (.D, [1, 0, 1, 1, 1, 1]), (.D, [1, 0, 1, 1, 1, 1, 0]), (.D, [1, 1, 1, 0, 1, 0, 1]),
    (.D, [1, 1, 1, 0, 1, 1, 1])]),
  (.C, [0, 1, 1], [(.D, [1, 1, 1])]),
  (.C, [1, 1, 0], [(.D, [1, 0, 1, 0, 1, 0, 1]), (.D, [1, 0, 1, 0, 1, 1, 1]),
    (.D, [1, 0, 1, 1, 1]), (.D, [1, 0, 1, 1, 1, 0, 1])]),
  (.C, [1, 1, 1], [(.B, [0, 1, 0, 1, 0, 1, 0]), (.B, [0, 1, 0, 1, 0, 1, 1]),
    (.B, [0, 1, 0, 1, 1, 1]), (.B, [0, 1, 0, 1, 1, 1, 0]), (.D, [1, 0, 1, 0, 1, 0, 1]),
    (.D, [1, 0, 1, 0, 1, 1, 1])]),
  (.C, [0, 1, 1, 1], [(.D, [1, 1, 1, 1])]),
  (.C, [1, 0, 1, 0], [(.B, [0, 1, 0, 1, 0, 1, 1]), (.B, [0, 1, 0, 1, 1, 1, 0]),
    (.B, [0, 1, 0, 1, 1, 1, 1]), (.B, [0, 1, 1, 1, 0, 1, 0]), (.B, [0, 1, 1, 1, 0, 1, 1])]),
  (.C, [1, 0, 1, 1], [(.B, [0, 1, 1, 1])]),
  (.C, [1, 1, 1, 0], [(.B, [0, 1, 0, 1, 0, 1, 0]), (.B, [0, 1, 0, 1, 0, 1, 1]),
    (.B, [0, 1, 0, 1, 1, 1]), (.B, [0, 1, 0, 1, 1, 1, 0])]),
  (.C, [1, 1, 1, 1], [(.B, [0, 1, 0, 1, 0, 1, 0]), (.B, [0, 1, 0, 1, 0, 1, 1]),
    (.D, [1, 0, 1, 0, 1, 0, 1]), (.D, [1, 0, 1, 0, 1, 1, 1])]),
  (.C, [0, 1, 0, 1, 0], [(.D, [1, 1, 1, 0, 1, 0, 1]), (.D, [1, 1, 1, 0, 1, 1, 1])]),
  (.C, [0, 1, 0, 1, 1], [(.D, [1, 0, 1, 0, 1, 1, 1]), (.D, [1, 0, 1, 1, 1, 0, 1]),
    (.D, [1, 1, 1, 0, 1, 0, 1])]),
  (.C, [0, 1, 1, 1, 0], [(.D, [1, 1, 1, 1, 0])]),
  (.C, [1, 0, 1, 1, 1], [(.B, [0, 1, 1, 1, 1])]),
  (.C, [0, 1, 0, 1, 1, 1], [(.D, [1, 0, 1, 1, 1, 0, 1]), (.D, [1, 1, 1, 0, 1, 0, 1])]),
  (.C, [1, 0, 1, 0, 1, 0], [(.B, [0, 1, 1, 1, 0, 1, 0]), (.B, [0, 1, 1, 1, 0, 1, 1])]),
  (.C, [1, 0, 1, 0, 1, 1], [(.B, [0, 1, 0, 1, 0, 1, 1]), (.B, [0, 1, 0, 1, 1, 1, 0]),
    (.B, [0, 1, 1, 1, 0, 1, 0])]),
  (.C, [1, 0, 1, 1, 1, 0], [(.B, [0, 1, 1, 1, 1, 0])]),
  (.C, [1, 1, 0, 1, 1, 1], [(.D, [1, 0, 1, 1, 1, 1])]),
  (.C, [0, 1, 0, 1, 0, 1, 0], [(.D, [1, 1, 1, 0, 1, 0, 1]), (.D, [1, 1, 1, 0, 1, 1, 1])]),
  (.C, [0, 1, 0, 1, 0, 1, 1], [(.D, [1, 1, 1, 0, 1, 1, 1])]),
  (.C, [0, 1, 0, 1, 1, 1, 0], [(.D, [1, 1, 1, 0, 1, 0, 1])]),
  (.C, [0, 1, 0, 1, 1, 1, 1], [(.D, [1, 0, 1, 1, 1, 0, 1]), (.D, [1, 1, 1, 0, 1, 0, 1])]),
  (.C, [0, 1, 1, 1, 0, 1, 0], [(.D, [1, 1, 1, 1, 0, 1, 0])]),
  (.C, [0, 1, 1, 1, 0, 1, 1], [(.D, [1, 1, 1, 1, 0, 1, 1])]),
  (.C, [1, 1, 0, 1, 0, 1, 0], [(.D, [1, 0, 1, 1, 1, 0, 1])]),
  (.C, [1, 1, 0, 1, 0, 1, 1], [(.D, [1, 0, 1, 0, 1, 0, 1]), (.D, [1, 0, 1, 0, 1, 1, 1]),
    (.D, [1, 0, 1, 1, 1, 0, 1])]),
  (.C, [1, 1, 0, 1, 1, 1, 0], [(.D, [1, 0, 1, 1, 1, 1, 0])])]

/-- Every key of the table is closed. -/
theorem table_check : check table = true := by decide +kernel

/-- From the empty prefix, about which nothing is known, `Phi` halts or
    reaches the glider within four steps. -/
theorem table_ok : ok table 4 [] = true := by decide +kernel

/-! ## The eight steps -/

theorem A0H (L R : Word) : Halts machine (.running sA (Tape.atL (O :: L) R)) :=
  ⟨1, step_atL_halt machine (q := sA) (a := O) rfl L R⟩

theorem A1L (L R : Word) :
    Reaches machine (.running sA (Tape.atL (I :: L) R)) (.running sB (Tape.atL L (O :: R))) :=
  Reaches.atL_left machine (q := sA) (a := I) (w := O) (q' := sB) rfl L R

theorem B0L (L R : Word) :
    Reaches machine (.running sB (Tape.atR L (O :: R))) (.running sC (Tape.atL L (I :: R))) :=
  Reaches.atR_left machine (q := sB) (a := O) (w := I) (q' := sC) rfl L R

theorem B1R (L R : Word) :
    Reaches machine (.running sB (Tape.atR L (I :: R))) (.running sD (Tape.atR (I :: L) R)) :=
  Reaches.atR_right machine (q := sB) (a := I) (w := I) (q' := sD) rfl L R

theorem C0L (L R : Word) :
    Reaches machine (.running sC (Tape.atL (O :: L) R)) (.running sA (Tape.atL L (I :: R))) :=
  Reaches.atL_left machine (q := sC) (a := O) (w := I) (q' := sA) rfl L R

theorem C1L (L R : Word) :
    Reaches machine (.running sC (Tape.atL (I :: L) R)) (.running sC (Tape.atL L (I :: R))) :=
  Reaches.atL_left machine (q := sC) (a := I) (w := I) (q' := sC) rfl L R

theorem D0R (L R : Word) :
    Reaches machine (.running sD (Tape.atR L (O :: R))) (.running sB (Tape.atR (I :: L) R)) :=
  Reaches.atR_right machine (q := sD) (a := O) (w := I) (q' := sB) rfl L R

theorem D1R (L R : Word) :
    Reaches machine (.running sD (Tape.atR L (I :: R))) (.running sB (Tape.atR (O :: L) R)) :=
  Reaches.atR_right machine (q := sD) (a := I) (w := O) (q' := sB) rfl L R

/-- A visit that comes back onto a 1: `D` erases it and `B` keeps it, and
    both move on. -/
theorem flipR (e : Exit) (L R : Word) :
    Reaches machine (.running e.state (Tape.atR L (I :: R)))
      (.running e.flip.state (Tape.atR (e.cell :: L) R)) := by
  cases e
  · exact B1R L R
  · exact D1R L R

/-! ## Prefixes -/

/-- `p` is a prefix of `w`, with blanks beyond the end of `w`. -/
def Pre : Word → Word → Prop
  | [], _ => True
  | x :: p, w => x = w.headD O ∧ Pre p w.tail

theorem pre_take : ∀ (k : Nat) (p w : Word), Pre p w → Pre (p.take k) w
  | 0, _, _, _ => trivial
  | _ + 1, [], _, _ => trivial
  | k + 1, _ :: p, w, h => ⟨h.1, pre_take k p w.tail h.2⟩

theorem pre_trunc {x : Fin 2} {u w : Word} (h : Pre u w) : Pre (trunc (x :: u)) (x :: w) :=
  pre_take K (x :: u) (x :: w) ⟨rfl, h⟩

theorem pre_trunc2 {x y : Fin 2} {u w : Word} (h : Pre u w) :
    Pre (trunc (x :: y :: u)) (x :: y :: w) :=
  pre_take K (x :: y :: u) (x :: y :: w) ⟨rfl, rfl, h⟩

theorem heads_spec {p : Word} {x : Fin 2} {v : Word} (h : Pre p (x :: v)) :
    ∃ rest, (x, rest) ∈ heads p ∧ Pre rest v := by
  cases p with
  | nil => exact ⟨[], by rcases symbol_cases x with rfl | rfl <;> simp [heads], trivial⟩
  | cons y p =>
    have h1 : y = x := h.1
    subst h1
    exact ⟨p, by simp [heads], h.2⟩

theorem take3 : ∀ {p w : Word}, Pre p w → glide p = true → w.take 3 = [O, I, I]
  | a :: b :: c :: p, w, h, hg => by
    have hg' : a = O ∧ b = I ∧ c = I := by simpa [glide] using hg
    obtain ⟨rfl, rfl, rfl⟩ := hg'
    obtain ⟨h1, h2, h3, -⟩ := h
    rcases w with _ | ⟨a', _ | ⟨b', _ | ⟨c', w⟩⟩⟩
    · exact absurd h2 (by simp)
    · exact absurd h2 (by simp)
    · exact absurd h3 (by simp)
    · have e1 : a' = O := h1.symm
      have e2 : b' = I := h2.symm
      have e3 : c' = I := h3.symm
      subst e1 e2 e3
      rfl
  | [], _, _, hg => by simp [glide] at hg
  | [_], _, _, hg => by simp [glide] at hg
  | [_, _], _, _, hg => by simp [glide] at hg

/-! ## What the checked table gives -/

theorem keyOK_of_has {q : V} {p : Word} (h : has table q p = true) : keyOK table q p = true := by
  unfold has at h
  rw [List.any_eq_true] at h
  obtain ⟨e, he, hq⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  exact List.all_eq_true.mp table_check e he

/-- At a key of the table that is a prefix of `x :: v`: a prefix of `v` with
    the keys the table looks up from it present, and the outcomes it
    computes from them in the table. -/
theorem table_at {q : V} {p : Word} (hp : has table q p = true) {x : Fin 2} {v : Word}
    (hpre : Pre p (x :: v)) :
    ∃ rest, Pre rest v ∧ (∀ k ∈ refsAt table q x rest, has table k.1 k.2 = true) ∧
      ∀ o ∈ stepAt table q x rest, o ∈ get table q p := by
  obtain ⟨rest, hx, hrest⟩ := heads_spec hpre
  have h := keyOK_of_has hp
  unfold keyOK at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  refine ⟨rest, hrest, fun k hk => List.all_eq_true.mp (h.1 _ hx) k hk, fun o ho => ?_⟩
  have := h.2 o (List.mem_flatMap.mpr ⟨_, hx, ho⟩)
  simpa using this

/-! ## Visits to the left -/

/-- A visit's outcome is covered by the table: for every key of the table
    that is a prefix of the word visited, one of the key's outcomes has the
    state the visit comes back in and is a prefix of the word it leaves. -/
def Covered (q : V) (w : Word) (e : Exit) (w' : Word) : Prop :=
  ∀ p, has table q p = true → Pre p w → ∃ u, (e, u) ∈ get table q p ∧ Pre u w'

/-- The visit to the left in state `q` onto the word `w`: from the head on
    the first cell of `w`, with `R` on its right, the machine halts, or it
    comes back onto the first cell of `R` in `B` or `D`, with `w` rewritten
    in place, and the table covers how. -/
def Visit (q : V) (w : Word) : Prop :=
  ∀ R : Word, Halts machine (.running q.state (Tape.atL w R)) ∨
    ∃ (e : Exit) (w' : Word), w'.length = w.length ∧
      Reaches machine (.running q.state (Tape.atL w R)) (.running e.state (Tape.atR w' R)) ∧
      Covered q w e w'

/-- A visit that reaches the blank end halts. -/
theorem visit_nil (q : V) : Visit q [] := by
  intro R
  left
  cases q
  · exact ⟨1, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨2, rfl⟩

/-- A visit that writes a 1, makes one visit one cell further left, and moves
    on from the 1: `B` on a 0, and `C`. -/
theorem visit_flip {q s : V} {x : Fin 2} {v : Word}
    (hmove : ∀ R, Reaches machine (.running q.state (Tape.atL (x :: v) R))
      (.running s.state (Tape.atL v (I :: R))))
    (hsub : Visit s v)
    (hrefs : ∀ rest, (s, rest) ∈ refsAt table q x rest)
    (hstep : ∀ rest, stepAt table q x rest = (get table s rest).map flipO) :
    Visit q (x :: v) := by
  intro R
  rcases hsub (I :: R) with hh | ⟨e, v', hlen, hr, hc⟩
  · exact Or.inl ((hmove R).halts_of hh)
  · refine Or.inr ⟨e.flip, e.cell :: v', by simp [hlen],
      (hmove R).trans (hr.trans (flipR e v' R)), ?_⟩
    intro p hp hpre
    obtain ⟨rest, hrest, hr', hs⟩ := table_at hp hpre
    obtain ⟨u, hu, hpu⟩ := hc rest (hr' _ (hrefs rest)) hrest
    exact ⟨trunc (e.cell :: u), hs _ (hstep rest ▸ List.mem_map_of_mem hu), pre_trunc hpu⟩

/-- `A` on a 1: it writes a 0 and visits in `B`; back in `D` it writes a 1
    and moves on, back in `B` it writes a 1 and visits in `C` again, on the
    word the first visit left. -/
theorem visitA1 (v : Word) (hB : Visit .B v)
    (hC : ∀ v' : Word, v'.length = v.length → Visit .C v') : Visit .A (I :: v) := by
  intro R
  have s1 := A1L v R
  rcases hB (O :: R) with hh | ⟨e1, v1, hlen1, hr1, hc1⟩
  · exact Or.inl (s1.halts_of hh)
  · cases e1 with
    | D =>
      refine Or.inr ⟨.B, I :: v1, by simp [hlen1], s1.trans (hr1.trans (D0R v1 R)), ?_⟩
      intro p hp hpre
      obtain ⟨rest, hrest, hrefs, hstep⟩ := table_at hp hpre
      obtain ⟨u1, hu1, hpu1⟩ := hc1 rest (hrefs (.B, rest) (by simp [refsAt])) hrest
      refine ⟨trunc (I :: u1), hstep _ ?_, pre_trunc hpu1⟩
      simp only [stepAt]
      exact List.mem_flatMap.mpr ⟨(.D, u1), hu1, by simp⟩
    | B =>
      have s2 := B0L v1 R
      rcases hC v1 hlen1 (I :: R) with hh | ⟨e2, v2, hlen2, hr2, hc2⟩
      · exact Or.inl ((s1.trans (hr1.trans s2)).halts_of hh)
      · refine Or.inr ⟨e2.flip, e2.cell :: v2, by simp [hlen2, hlen1],
          s1.trans (hr1.trans (s2.trans (hr2.trans (flipR e2 v2 R)))), ?_⟩
        intro p hp hpre
        obtain ⟨rest, hrest, hrefs, hstep⟩ := table_at hp hpre
        obtain ⟨u1, hu1, hpu1⟩ := hc1 rest (hrefs (.B, rest) (by simp [refsAt])) hrest
        have hC1 : has table .C u1 = true := by
          refine hrefs (.C, u1) ?_
          simp only [refsAt]
          exact List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨(.B, u1), hu1, by simp⟩)
        obtain ⟨u2, hu2, hpu2⟩ := hc2 u1 hC1 hpu1
        refine ⟨trunc (e2.cell :: u2), hstep _ ?_, pre_trunc hpu2⟩
        simp only [stepAt]
        exact List.mem_flatMap.mpr ⟨(.B, u1), hu1, by simp; exact ⟨_, _, hu2, rfl⟩⟩

/-- Every visit halts or comes back, by induction on the length of the
    word. -/
theorem visit : ∀ (n : Nat) (w : Word), w.length ≤ n → ∀ q, Visit q w
  | _, [], _, q => visit_nil q
  | 0, _ :: _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | n + 1, x :: v, h, q => by
    have hv : v.length ≤ n := Nat.le_of_succ_le_succ h
    cases q with
    | A =>
      rcases symbol_cases x with rfl | rfl
      · intro R
        exact Or.inl (A0H v R)
      · exact visitA1 v (visit n v hv .B) (fun v' hl => visit n v' (hl ▸ hv) .C)
    | B =>
      rcases symbol_cases x with rfl | rfl
      · exact visit_flip (s := .C) (fun R => B0L v R) (visit n v hv .C)
          (by simp [refsAt]) fun _ => rfl
      · intro R
        refine Or.inr ⟨.D, I :: v, rfl, B1R v R, ?_⟩
        intro p hp hpre
        obtain ⟨rest, hrest, -, hstep⟩ := table_at hp hpre
        exact ⟨trunc (I :: rest), hstep _ (by simp [stepAt]), pre_trunc hrest⟩
    | C =>
      rcases symbol_cases x with rfl | rfl
      · exact visit_flip (s := .A) (fun R => C0L v R) (visit n v hv .A)
          (by simp [refsAt]) fun _ => rfl
      · exact visit_flip (s := .C) (fun R => C1L v R) (visit n v hv .C)
          (by simp [refsAt]) fun _ => rfl

/-! ## The glider -/

/-- The glider: `B` on a blank with blanks on its right and `0 1 1` the three
    cells on its left, nearest first. -/
def glider (q : Fin 4) (t : Tape 2) : Bool :=
  decide (q = sB) && decide (t.head = O) && t.right.all (fun x => decide (x = O)) &&
    decide (t.left.take 3 = [O, I, I])

/-- Seven steps take the glider one cell further right, with one more 1
    behind it. -/
theorem glider_return (v r : Word) (hr : r.all (fun x => decide (x = O)) = true) :
    ∃ r', r'.all (fun x => decide (x = O)) = true ∧
      run machine 7 (.running sB ⟨O :: I :: I :: v, O, r⟩) =
        .running sB ⟨O :: I :: I :: I :: v, O, r'⟩ := by
  cases r with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons z r' =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨rfl, hr'⟩ := hr
    exact ⟨r', hr', rfl⟩

theorem isHalted_run_mono {c : Config 4 2} {j k : Nat} (hjk : j ≤ k)
    (h : (run machine j c).isHalted = true) : (run machine k c).isHalted = true := by
  obtain ⟨i, rfl⟩ : ∃ i, k = j + i := ⟨k - j, by omega⟩
  rw [run_add]
  cases hc : run machine j c with
  | halted t => rw [run_halted]; rfl
  | running q t => rw [hc] at h; exact absurd h Bool.false_ne_true

theorem glider_runs : ∀ (n j : Nat) (v r : Word), j < n →
    r.all (fun x => decide (x = O)) = true →
    (run machine j (.running sB ⟨O :: I :: I :: v, O, r⟩)).isHalted = false
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, j, v, r, hj, hr => by
    obtain ⟨r', hr', he⟩ := glider_return v r hr
    cases hh : (run machine j (.running sB ⟨O :: I :: I :: v, O, r⟩)).isHalted with
    | false => rfl
    | true =>
      exfalso
      by_cases h7 : 7 ≤ j
      · obtain ⟨i, rfl⟩ : ∃ i, j = 7 + i := ⟨j - 7, by omega⟩
        rw [run_add, he, glider_runs n i (I :: v) r' (by omega) hr'] at hh
        exact Bool.false_ne_true hh
      · have h' := isHalted_run_mono (Nat.le_of_lt (Nat.lt_of_not_le h7)) hh
        rw [he] at h'
        exact Bool.false_ne_true h'

theorem eq_of_take3 : ∀ {l : Word}, l.take 3 = [O, I, I] → ∃ v, l = O :: I :: I :: v
  | a :: b :: c :: v, h => by
    have h' : a = O ∧ b = I ∧ c = I := by simpa using h
    obtain ⟨rfl, rfl, rfl⟩ := h'
    exact ⟨v, rfl⟩
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h

/-- Nothing in the glider halts. -/
theorem closed_not_halts (q : Fin 4) (t : Tape 2) (h : glider q t = true) :
    ¬ HaltsFrom machine q t := by
  obtain ⟨l, a, r⟩ := t
  simp only [glider, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, hr⟩, hl⟩ := h
  obtain ⟨v, rfl⟩ := eq_of_take3 hl
  rintro ⟨k, hk⟩
  rw [glider_runs (k + 1) k v r (Nat.lt_succ_self k) hr] at hk
  exact Bool.false_ne_true hk

/-! ## Over blanks -/

/-- The run from `c` halts or meets the glider. -/
abbrev Settles (c : Config 4 2) : Prop := Rank.Reaches machine (stopAt glider) c

theorem settles_of_reaches {c c' : Config 4 2} (h : Reaches machine c c') (h' : Settles c') :
    Settles c :=
  Rank.reaches_of_reaches h h'

theorem settles_of_halts {c : Config 4 2} (h : Halts machine c) : Settles c :=
  reaches_stop_of_halts glider machine c h

theorem glide_settles {p w : Word} (hg : glide p = true) (hpre : Pre p w) :
    Settles (.running sB (Tape.atR w [])) := by
  refine ⟨0, ?_⟩
  have h3 := take3 hpre hg
  show glider sB (Tape.atR w []) = true
  simp [glider, Tape.atR, Utmost.blank, h3]

/-- `B` on the blank past the right end, with `w` on its left, halts or meets
    the glider, if the bound on `Phi` holds at a prefix of `w`: by induction
    on the bound. -/
theorem phi_sound : ∀ (k : Nat) (p w : Word), ok table k p = true → Pre p w →
    Settles (.running sB (Tape.atR w []))
  | 0, _, _, hok, hpre => glide_settles hok hpre
  | k + 1, p, w, hok, hpre => by
    simp only [ok, Bool.or_eq_true, Bool.and_eq_true] at hok
    rcases hok with hg | ⟨hC, hall⟩
    · exact glide_settles hg hpre
    · have s1 : Reaches machine (.running sB (Tape.atR w [])) (.running sC (Tape.atL w [I])) :=
        B0L w []
      rcases visit _ w (Nat.le_refl _) .C [I] with hh | ⟨e, w', -, hr, hc⟩
      · exact settles_of_halts (s1.halts_of hh)
      · obtain ⟨u, hu, hpu⟩ := hc p hC hpre
        have hmem := List.all_eq_true.mp hall _ (List.mem_map.mpr ⟨(e, u), hu, rfl⟩)
        cases e with
        | D =>
          exact settles_of_reaches (s1.trans (hr.trans (D1R w' [])))
            (phi_sound k (trunc (O :: u)) (O :: w') hmem (pre_trunc hpu))
        | B =>
          exact settles_of_reaches (s1.trans (hr.trans ((B1R w' []).trans (D0R (I :: w') []))))
            (phi_sound k (trunc (I :: I :: u)) (I :: I :: w') hmem (pre_trunc2 hpu))

/-- Over blanks every run halts or meets the glider within four visits. -/
theorem blank_phase (L : Word) : Settles (.running sB (Tape.atR L [])) :=
  phi_sound 4 [] L table_ok trivial

/-! ## The walk -/

/-- A head that has just stepped right onto the first cell of `R`, in `B` or
    `D`, halts or meets the glider: by induction on `R`. Each cell takes at
    most one visit to the left before the head moves on. -/
theorem arrive : ∀ (R L : Word) (e : Exit), Settles (.running e.state (Tape.atR L R))
  | [], L, .B => blank_phase L
  | [], L, .D => settles_of_reaches (D0R L []) (blank_phase (I :: L))
  | x :: R, L, e => by
    rcases symbol_cases x with rfl | rfl <;> cases e
    · rcases visit _ L (Nat.le_refl _) .C (I :: R) with hh | ⟨e, L', -, hr, -⟩
      · exact settles_of_halts ((B0L L R).halts_of hh)
      · exact settles_of_reaches ((B0L L R).trans (hr.trans (flipR e L' R))) (arrive R _ _)
    · exact settles_of_reaches (D0R L R) (arrive R _ .B)
    · exact settles_of_reaches (B1R L R) (arrive R _ .D)
    · exact settles_of_reaches (D1R L R) (arrive R _ .B)

/-- Every configuration halts or meets the glider. `A` and `C` are one visit
    from a head that has stepped right. -/
theorem settles : ∀ c : Config 4 2, Settles c
  | .halted _ => ⟨0, rfl⟩
  | .running q ⟨l, a, r⟩ => by
    rcases state_cases q with rfl | rfl | rfl | rfl
    · rcases symbol_cases a with rfl | rfl
      · exact settles_of_halts (A0H l r)
      · rcases visit _ l (Nat.le_refl _) .B (O :: r) with hh | ⟨e, l', -, hr, -⟩
        · exact settles_of_halts ((A1L l r).halts_of hh)
        · exact settles_of_reaches ((A1L l r).trans hr) (arrive _ _ _)
    · exact arrive (a :: r) l .B
    · rcases visit _ (a :: l) (Nat.le_refl _) .C r with hh | ⟨e, l', -, hr, -⟩
      · exact settles_of_halts hh
      · exact settles_of_reaches hr (arrive _ _ _)
    · exact arrive (a :: r) l .D

/-- The decider: simulate until the machine halts or meets the glider. -/
def decider : Fin 4 → Tape 2 → Bool := decideByStop machine glider settles

/-- Halting of `---0LB_1LC1RD_1LA1LC_1RB0RB` is decided from every state and
    every tape. -/
theorem decided : MachineDecidedBy machine decider :=
  machineDecidedBy_of_stop closed_not_halts settles

end Decidability.M4N2.Docket.Zigzag6
