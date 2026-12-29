import Utmost.Sweep
import Utmost.Universality

/-!
# Rule 110 on finite configurations, as a Turing machine

Rule 110 on `ℤ` with every cell outside a finite window `0`. A row is a word
`x : List Bool`, the cells `0 .. n - 1`; the next row is `next x`, the cells
`-1 .. n - 1` (the left edge grows by one cell a step, the rightmost `1`
never moves). `getD_next` says that this is Rule 110 cell by cell.

`F.machine`, the table

`1LD1RA2RB_2LD2RA2RC_2LD2RA1RC_0RA1LD2LD`

(`R110F`, `universality/no-shuttle.md` §7), runs it exactly: from the word
written as `1` (a `0` cell) and `2` (a `1` cell) on a blank tape, state `A`
on its first cell, one round (a pass to the right and a walk back) leaves
`next x` in the same place (`F.round`, `F.simulates`). It never halts.

`H6.machine`, the table

`---1RA2RB_2LE2RA2RC_2LD2RA1RC_0RA1LD2LD_------2LF_---1LD---`

(`R110H6`, `universality/rule110-halt.md`), is `R110F` with a two-state
detour on the way back: it halts in the round whose word ends `1 0 1`, and
otherwise does what `R110F` does (`H6.round`, `H6.halts_round`). On words
that end in `1` (a *wall*) and have at least three cells, that is
`halts_iff`: it halts iff some row ends `1 0 1`.

`H4.machine`, the table

`---1RA2RB---_3LD2RA2RC2RC_2LD2RA1RC1RA_0RA1LD2LD---`

(`R110H4`), does the same at `(4, 4)` with a fourth symbol in place of the
two states: a pass that ends after `0 1` writes the new wall as `3`, and the
next pass halts if it reads that `3` after `1 1`, which happens exactly when
the marked row ended `1 0 1` (`H4.halts_iff`, same statement).

`Universal E` is the statement these machines need from the cellular
automaton side: a computable encoding of every binary Turing machine with
its input as such a word, with `M` halting iff some later row satisfies
`E`. `H6.witness` and `H4.witness` turn `Universal ends101` into a
`UniformUTMWitness` at `(6, 3)` and at `(4, 4)`. `ends101` is the event
because a wall ends `1 0 1` exactly when it has left the period-3 wall class,
which it cannot re-enter (`universality/rule110-halt.md`).

`Universal ends101` has no inhabitant, so both witnesses are vacuous: no
finite row keeps its wall in the period-3 class for ever, every valid row
eventually ends `1 0 1`, and `H6` and `H4` halt on every valid word
(`universality/rule110-engine.md` §1, a hand proof with exhaustive checks,
not yet in Lean). A period-3 wall drags the period-9 background left at
speed 1, the same speed as the left front, whose depths are eventually
periodic with power-of-two periods, while the background read along the
front has period 9 and is not constant. The simulation theorems
(`F.simulates`, `H6.halts_iff`, `H4.halts_iff`) stand on their own.
-/

namespace Utmost

namespace R110

/-! ## The rule -/

/-- Rule 110: `F(l, c, r) = (c ∧ ¬l) ∨ (c ⊕ r)`. -/
def rule (l c r : Bool) : Bool := (c && !l) || (c != r)

/-- The truth table, Wolfram's number 110 = `01101110` read from `111` down
    to `000`. -/
theorem rule_table :
    rule true true true = false ∧ rule true true false = true ∧
    rule true false true = true ∧ rule true false false = false ∧
    rule false true true = true ∧ rule false true false = true ∧
    rule false false true = true ∧ rule false false false = false := by decide

/-- The next row over a window, given the two cells left of it (`l`, `c`)
    and the window `x`: one cell for each of `c` and the cells of `x`, with
    `0` past the right end. -/
def windows : Bool → Bool → List Bool → List Bool
  | l, c, [] => [rule l c false]
  | l, c, r :: rs => rule l c r :: windows c r rs

/-- One step of Rule 110 on a finite row on a `0` background: the row on
    cells `0 .. n - 1` goes to the row on `-1 .. n - 1`. -/
def next (x : List Bool) : List Bool := windows false false x

theorem windows_getD (x : List Bool) : ∀ (l c : Bool) (j : Nat),
    (windows l c x).getD j false =
      rule ((l :: c :: x).getD j false) ((l :: c :: x).getD (j + 1) false)
        ((l :: c :: x).getD (j + 2) false) := by
  induction x with
  | nil =>
    intro l c j
    match j with
    | 0 => rfl
    | 1 => cases c <;> rfl
    | j + 2 => simp [windows, rule]
  | cons r rs ih =>
    intro l c j
    match j with
    | 0 => rfl
    | j + 1 => simpa [windows] using ih c r j

/-- `next` is Rule 110 on `ℤ` with zeros outside the window: cell `j` of
    `next x` is cell `j - 1`, and it is the rule applied to cells
    `j - 2, j - 1, j` of `x`, reading `0` left of cell `0` and right of the
    last cell. Cells left of `-1` stay `0` since `F(0, 0, 0) = 0`. -/
theorem getD_next (x : List Bool) (j : Nat) :
    (next x).getD j false =
      rule ((false :: false :: x).getD j false) ((false :: false :: x).getD (j + 1) false)
        ((false :: false :: x).getD (j + 2) false) :=
  windows_getD x false false j

theorem length_windows (x : List Bool) : ∀ l c, (windows l c x).length = x.length + 1 := by
  induction x with
  | nil => intro l c; rfl
  | cons r rs ih => intro l c; simp [windows, ih]

theorem length_next (x : List Bool) : (next x).length = x.length + 1 := length_windows x _ _

/-! ## The pass as a transducer -/

/-- The state of the pass to the right: `a` after a `0` cell, `b` after
    `0 1`, `c` after `1 1`. `F(l, 0, r) = r` does not need `l`. -/
inductive PS
  | a
  | b
  | c
  deriving DecidableEq, Repr

/-- What the pass writes when it reads `r`: the next value of the cell left
    of `r`. -/
def PS.out : PS → Bool → Bool
  | .a, r => r
  | .b, _ => true
  | .c, r => !r

/-- The pass state after reading `r`. -/
def PS.next : PS → Bool → PS
  | _, false => .a
  | .a, true => .b
  | .b, true => .c
  | .c, true => .c

/-- The outputs of the pass across `x`, one per cell read. -/
def outs : PS → List Bool → List Bool
  | _, [] => []
  | s, r :: rs => s.out r :: outs (s.next r) rs

/-- The pass state after `x`. -/
def fin : PS → List Bool → PS
  | s, [] => s
  | s, r :: rs => fin (s.next r) rs

theorem outs_append (y z : List Bool) : ∀ s, outs s (y ++ z) = outs s y ++ outs (fin s y) z := by
  induction y with
  | nil => intro s; rfl
  | cons r rs ih => intro s; simp [outs, fin, ih]

theorem fin_append (y z : List Bool) : ∀ s, fin s (y ++ z) = fin (fin s y) z := by
  induction y with
  | nil => intro s; rfl
  | cons r rs ih => intro s; simp [fin, ih]

theorem length_outs (x : List Bool) : ∀ s, (outs s x).length = x.length := by
  induction x with
  | nil => intro s; rfl
  | cons r rs ih => intro s; simp [outs, ih]

/-- `s` stands for the two cells `l c` left of the head. -/
def PS.rep : PS → Bool → Bool → Prop
  | .a, _, v => v = false
  | .b, u, v => u = false ∧ v = true
  | .c, u, v => u = true ∧ v = true

@[simp] theorem PS.next_false (s : PS) : s.next false = .a := by cases s <;> rfl
@[simp] theorem PS.a_next_true : PS.a.next true = .b := rfl
@[simp] theorem PS.b_next_true : PS.b.next true = .c := rfl
@[simp] theorem PS.c_next_true : PS.c.next true = .c := rfl
@[simp] theorem PS.next_true_true (s : PS) : (s.next true).next true = .c := by cases s <;> rfl
@[simp] theorem PS.a_out (r : Bool) : PS.a.out r = r := rfl
@[simp] theorem PS.b_out (r : Bool) : PS.b.out r = true := rfl
@[simp] theorem PS.c_out (r : Bool) : PS.c.out r = !r := rfl
/-- After a `1` the pass is in `B` or `C`, which write `1` before a `0`. -/
@[simp] theorem PS.next_true_out_false (s : PS) : (s.next true).out false = true := by
  cases s <;> rfl

theorem PS.rule_eq {s : PS} {u v : Bool} (h : s.rep u v) (r : Bool) : rule u v r = s.out r := by
  cases s <;> simp only [PS.rep] at h
  · subst h; cases u <;> cases r <;> rfl
  · obtain ⟨rfl, rfl⟩ := h; cases r <;> rfl
  · obtain ⟨rfl, rfl⟩ := h; cases r <;> rfl

theorem PS.rep_next {s : PS} {u v : Bool} (h : s.rep u v) (r : Bool) : (s.next r).rep v r := by
  cases r
  · simp [PS.rep]
  · cases s <;> simp only [PS.rep] at h
    · subst h; exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

theorem windows_eq (x : List Bool) : ∀ (s : PS) (u v : Bool), s.rep u v →
    windows u v x = outs s x ++ [(fin s x).out false] := by
  induction x with
  | nil => intro s u v h; simp [windows, outs, fin, PS.rule_eq h]
  | cons r rs ih =>
    intro s u v h
    simp [windows, outs, fin, PS.rule_eq h, ih (s.next r) v r (PS.rep_next h r)]

/-- The pass computes the next row: one output per cell, and the last cell
    from the virtual `0` past the right end. -/
theorem next_eq (x : List Bool) : next x = outs .a x ++ [(fin .a x).out false] :=
  windows_eq x .a false false (by simp [PS.rep])

/-! ## Words with a wall -/

/-- A word with a wall and at least three cells: it ends in `1`, so its
    right end never moves. -/
def Valid (x : List Bool) : Prop := ∃ y a b, x = y ++ [a, b, true]

/-- The halting event of `H6.machine`: the row ends `1 0 1`. -/
def ends101 (x : List Bool) : Bool :=
  match x.reverse with
  | true :: false :: true :: _ => true
  | _ => false

theorem ends101_wall (y : List Bool) (a b : Bool) :
    ends101 (y ++ [a, b, true]) = (a && !b) := by
  cases a <;> cases b <;> simp [ends101]

theorem fin_wall (y : List Bool) (a b : Bool) (s : PS) :
    (fin s (y ++ [a, b, true])).out false = true := by
  rw [fin_append]
  generalize fin s y = t
  cases t <;> cases a <;> cases b <;> rfl

/-- A list with at least two cells ends in two cells. -/
theorem split_two (l : List Bool) (h : 2 ≤ l.length) : ∃ y a b, l = y ++ [a, b] := by
  have hr : 2 ≤ l.reverse.length := by simpa using h
  have hl : l = l.reverse.reverse := (List.reverse_reverse l).symm
  match hm : l.reverse, hr with
  | b :: a :: z, _ => exact ⟨z.reverse, a, b, by rw [hl, hm]; simp⟩

theorem Valid.next {x : List Bool} (hx : Valid x) : Valid (next x) := by
  obtain ⟨y, a, b, rfl⟩ := hx
  rw [next_eq, fin_wall]
  obtain ⟨z, c, d, hz⟩ := split_two (outs .a (y ++ [a, b, true]))
    (by rw [length_outs]; simp)
  exact ⟨z, c, d, by rw [hz]; simp⟩

theorem Valid.iter {x : List Bool} (hx : Valid x) : ∀ k, Valid (iter R110.next k x)
  | 0 => hx
  | k + 1 => Valid.iter hx.next k

/-! ## The interface to the cellular automaton side -/

/-- Rule 110 is universal from finite configurations with halting event
    `E`: every binary Turing machine `M`, state `q` and finite tape `t` have a
    computable encoding as a word with a wall, and `M` halts from `(q, t)`
    iff some row of Rule 110 from that word satisfies `E`. Nothing here is
    proved; it is what `H6.witness` needs (with `E = ends101`). -/
structure Universal (E : List Bool → Bool) where
  encode : ∀ {m : Nat}, TM m 2 → Fin m → Tape 2 → List Bool
  valid : ∀ {m : Nat} (M : TM m 2) (q : Fin m) (t : Tape 2), Valid (encode M q t)
  correct : ∀ {m : Nat} (M : TM m 2) (q : Fin m) (t : Tape 2),
    (∃ k, E (iter R110.next k (encode M q t)) = true) ↔ HaltsFrom M q t

/-! ## The sweep machines, in general -/

/-- A cell: `1` for a `0`, `2` for a `1`; the blank `0` is outside the row. -/
def sym : Bool → Fin 3
  | false => ⟨1, by omega⟩
  | true => ⟨2, by omega⟩

/-- The pass to the right, for any table with `R110F`'s pass entries on
    cells written by `e`. -/
theorem pass {m n : Nat} [NeZero n] (M : TM m n) (e : Bool → Fin n) (q : PS → Fin m)
    (hpass : ∀ s r, M.trans (q s) (e r) = .step (e (s.out r)) .R (q (s.next r)))
    (x : List Bool) : ∀ (s : PS) (L R : List (Fin n)),
    Reaches M (.running (q s) (Tape.atR L (x.map e ++ R)))
      (.running (q (fin s x)) (Tape.atR ((outs s x).reverse.map e ++ L) R)) := by
  induction x with
  | nil => intro s L R; exact Reaches.refl M _
  | cons r rs ih =>
    intro s L R
    refine (Reaches.atR_right M (hpass s r) L _).trans ?_
    have := ih (s.next r) (e (s.out r) :: L) R
    simpa [outs, fin, List.map_append] using this

/-- The walk back to the left end and the turn into `A`, from a tape whose
    left end has no blank stored or one. -/
theorem home {m n : Nat} [NeZero n] (M : TM m n) (e : Bool → Fin n) (qD qA : Fin m)
    (hD : ∀ r, M.trans qD (e r) = .step (e r) .L qD)
    (hDb : M.trans qD (blank n) = .step (blank n) .R qA)
    (xs : List Bool) (L R : List (Fin n)) (hL : L = [] ∨ L = [blank n]) :
    Reaches M (.running qD (Tape.atL (xs.reverse.map e ++ L) R))
      (.running qA (Tape.atR [blank n] (xs.map e ++ R))) := by
  have hloop : (xs.reverse.map e).all (M.loops .L qD) = true := by
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha
    simp [TM.loops, hD r]
  have hw : ∀ r, M.write qD (e r) = e r := fun r => by simp [TM.write, hD r]
  refine (Reaches.sweepL M qD _ hloop L R).trans ?_
  have hend : Tape.atL L (xs.map e ++ R) = Tape.atR [] (blank n :: (xs.map e ++ R)) := by
    rcases hL with rfl | rfl <;> rfl
  have hmap : (xs.reverse.map e).reverse.map (M.write qD) = xs.map e := by
    simp [List.map_reverse, Function.comp_def, hw]
  rw [hmap, hend]
  exact Reaches.atR_right M hDb [] _

theorem tape_ofList {n : Nat} [NeZero n] (l : List (Fin n)) : Tape.ofList l = Tape.atR [] l := by
  cases l <;> rfl

/-- A round lengthens the row by one cell, so it is at least one step. -/
theorem round_iter {m n : Nat} [NeZero n] {M : TM m n} {q q' : Fin m} {L L' l l' : List (Fin n)}
    (h : Reaches M (.running q (Tape.atR L l)) (.running q' (Tape.atR L' l')))
    (hl : l ≠ []) (hlen : l'.length = l.length + 1) :
    ∃ k, 0 < k ∧ iter (step M) k (.running q (Tape.atR L l)) = .running q' (Tape.atR L' l') := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l =>
    refine Reaches.iter_pos_of_ne h ?_
    intro he
    injection he with _ ht
    have hr := congrArg (fun t => t.right.length) ht
    simp only [Tape.atR, List.tail_cons, List.length_tail] at hr
    simp only [List.length_cons] at hlen
    omega

theorem step_atR_nil_halt {m n : Nat} [NeZero n] (M : TM m n) {q : Fin m}
    (h : M.trans q (blank n) = .halt) (L : List (Fin n)) :
    (step M (.running q (Tape.atR L []))).isHalted = true := by
  simp [step, Tape.atR, h, Config.isHalted]

end R110

/-! ## `R110F`: Rule 110, no halt -/

namespace R110.F

open R110

/-- Standard-format TM (4, 3): `1LD1RA2RB_2LD2RA2RC_2LD2RA1RC_0RA1LD2LD` -/
def machine : TM 4 3 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 0, 2 => .step ⟨2, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨2, by omega⟩ .L ⟨3, by omega⟩
  | 1, 1 => .step ⟨2, by omega⟩ .R ⟨0, by omega⟩
  | 1, 2 => .step ⟨2, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨2, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨2, by omega⟩ .R ⟨0, by omega⟩
  | 2, 2 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 3, 2 => .step ⟨2, by omega⟩ .L ⟨3, by omega⟩
  | _, _ => .halt

/-- The pass states `A B C`. -/
def q : PS → Fin 4
  | .a => 0
  | .b => 1
  | .c => 2

theorem hpass (s : PS) (r : Bool) :
    machine.trans (q s) (sym r) = .step (sym (s.out r)) .R (q (s.next r)) := by
  cases s <;> cases r <;> rfl

theorem hturn (s : PS) : machine.trans (q s) (blank 3) = .step (sym (s.out false)) .L 3 := by
  cases s <;> rfl

theorem hD (r : Bool) : machine.trans 3 (sym r) = .step (sym r) .L 3 := by
  cases r <;> rfl

theorem hDb : machine.trans 3 (blank 3) = .step (blank 3) .R (q .a) := rfl

/-- One round: the word `x`, with nothing or one blank stored left of it,
    becomes `next x` with one blank stored, back in state `A` on its first
    cell. Every word, with or without a wall. -/
theorem round (x : List Bool) (L : List (Fin 3)) (hL : L = [] ∨ L = [blank 3]) :
    Reaches machine (.running (q .a) (Tape.atR L (x.map sym)))
      (.running (q .a) (Tape.atR [blank 3] ((next x).map sym))) := by
  have h1 := pass machine sym q hpass x .a L []
  rw [List.append_nil] at h1
  refine h1.trans ?_
  refine (Reaches.atR_nil_left machine (hturn (fin .a x)) _).trans ?_
  have h3 := home machine sym 3 (q .a) hD hDb (outs .a x) L [sym ((fin .a x).out false)] hL
  rw [next_eq, List.map_append]
  exact h3

/-- `R110F` runs Rule 110: after `n + 1` rounds from the word on a blank
    tape, the tape holds row `n + 1`. -/
theorem simulates (x : List Bool) (n : Nat) :
    Reaches machine (.running (q .a) (Tape.ofList (x.map sym)))
      (.running (q .a) (Tape.atR [blank 3] ((iter R110.next (n + 1) x).map sym))) := by
  rw [tape_ofList]
  induction n generalizing x with
  | zero => exact round x [] (.inl rfl)
  | succ n ih =>
    refine (round x [] (.inl rfl)).trans ?_
    have key : ∀ (k : Nat) (y : List Bool),
        Reaches machine (.running (q .a) (Tape.atR [blank 3] (y.map sym)))
          (.running (q .a) (Tape.atR [blank 3] ((iter R110.next k y).map sym))) := by
      intro k
      induction k with
      | zero => intro y; exact Reaches.refl _ _
      | succ k ihk => intro y; exact (round y [blank 3] (.inr rfl)).trans (ihk (R110.next y))
    exact key (n + 1) (R110.next x)

/-- `R110F` has no halt. -/
theorem no_halt (s : Fin 4) (a : Fin 3) : machine.trans s a ≠ .halt := by
  revert s a; decide

theorem never_halts (s : Fin 4) (t : Tape 3) : ¬ HaltsFrom machine s t :=
  not_halts_of_no_halt_trans machine no_halt s t

end R110.F

/-! ## `R110H6`: halt when the row ends `1 0 1` -/

namespace R110.H6

open R110

/-- Standard-format TM (6, 3):
    `---1RA2RB_2LE2RA2RC_2LD2RA1RC_0RA1LD2LD_------2LF_---1LD---` -/
def machine : TM 6 3 where
  trans q s := match q.val, s.val with
  | 0, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 0, 2 => .step ⟨2, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨2, by omega⟩ .L ⟨4, by omega⟩
  | 1, 1 => .step ⟨2, by omega⟩ .R ⟨0, by omega⟩
  | 1, 2 => .step ⟨2, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨2, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨2, by omega⟩ .R ⟨0, by omega⟩
  | 2, 2 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 3, 2 => .step ⟨2, by omega⟩ .L ⟨3, by omega⟩
  | 4, 2 => .step ⟨2, by omega⟩ .L ⟨5, by omega⟩
  | 5, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | _, _ => .halt

def q : PS → Fin 6
  | .a => 0
  | .b => 1
  | .c => 2

abbrev qD : Fin 6 := 3
abbrev qE : Fin 6 := 4
abbrev qF : Fin 6 := 5

theorem hpass (s : PS) (r : Bool) :
    machine.trans (q s) (sym r) = .step (sym (s.out r)) .R (q (s.next r)) := by
  cases s <;> cases r <;> rfl

theorem hD (r : Bool) : machine.trans qD (sym r) = .step (sym r) .L qD := by
  cases r <;> rfl

theorem hDb : machine.trans qD (blank 3) = .step (blank 3) .R (q .a) := rfl

/-- The pass across a word with a wall, stopped on the blank past it. -/
theorem pass_wall (y : List Bool) (a b : Bool) (L : List (Fin 3)) :
    Reaches machine (.running (q .a) (Tape.atR L ((y ++ [a, b, true]).map sym)))
      (.running (q (((fin .a y).next a).next b |>.next true))
        (Tape.atR ([sym ((((fin .a y).next a).next b).out true),
          sym (((fin .a y).next a).out b), sym ((fin .a y).out a)] ++
          (outs .a y).reverse.map sym ++ L) [])) := by
  have h := pass machine sym q hpass (y ++ [a, b, true]) .a L []
  rw [List.append_nil] at h
  simpa [outs_append, fin_append, outs, fin, List.reverse_append] using h

/-- A round on a word with a wall that does not end `1 0 1`. -/
theorem round (y : List Bool) (a b : Bool) (hab : (a && !b) = false) (L : List (Fin 3))
    (hL : L = [] ∨ L = [blank 3]) :
    Reaches machine (.running (q .a) (Tape.atR L ((y ++ [a, b, true]).map sym)))
      (.running (q .a) (Tape.atR [blank 3] ((next (y ++ [a, b, true])).map sym))) := by
  refine (pass_wall y a b L).trans ?_
  rw [next_eq, outs_append, fin_append]
  generalize hs : fin .a y = s
  cases b with
  | true =>
    -- the pass ends in `C`: the turn of `R110F`
    have hC : ((s.next a).next true).next true = .c := by cases s <;> cases a <;> rfl
    rw [hC]
    refine (Reaches.atR_nil_left machine (q := q .c) (q' := qD) (w := sym true) rfl _).trans ?_
    have h3 := home machine sym qD (q .a) hD hDb
      (outs .a y ++ [s.out a, (s.next a).out true, ((s.next a).next true).out true])
      L [sym true] hL
    simpa [outs, fin, hC, List.reverse_append, List.map_append] using h3
  | false =>
    have ha : a = false := by cases a <;> simp_all
    subst ha
    -- the pass ends in `B`; `E` skips a `1`, `F` reads a `0` and goes home
    have hB : ((s.next false).next false).next true = .b := by cases s <;> rfl
    rw [hB]
    refine (Reaches.atR_nil_left machine (q := q .b) (q' := qE) (w := sym true) rfl _).trans ?_
    simp only [PS.next_false, PS.a_out, List.cons_append]
    refine (Reaches.atL_left machine (q := qE) (q' := qF) (a := sym true) (w := sym true) rfl _ _).trans ?_
    refine (Reaches.atL_left machine (q := qF) (q' := qD) (a := sym false) (w := sym false) rfl _ _).trans ?_
    have h3 := home machine sym qD (q .a) hD hDb (outs .a y ++ [s.out false]) L
      [sym false, sym true, sym true] hL
    simpa [outs, fin, List.reverse_append, List.map_append] using h3

/-- A round on a word that ends `1 0 1` halts, at `(F, 2)`. -/
theorem halts_round (y : List Bool) (L : List (Fin 3)) :
    Halts machine (.running (q .a) (Tape.atR L ((y ++ [true, false, true]).map sym))) := by
  refine (pass_wall y true false L).halts_of ?_
  generalize fin .a y = s
  have hB : ((s.next true).next false).next true = .b := by cases s <;> rfl
  have hout : (s.next true).out false = true := by cases s <;> rfl
  rw [hB, hout]
  refine (Reaches.atR_nil_left machine (q := q .b) (q' := qE) (w := sym true) rfl _).halts_of ?_
  simp only [PS.out, List.cons_append]
  refine (Reaches.atL_left machine (q := qE) (q' := qF) (a := sym true) (w := sym true) rfl _ _).halts_of ?_
  exact ⟨1, step_atL_halt machine (q := qF) (a := sym true) rfl _ _⟩

/-- How the machine stands at the start of a round: state `A` on the first
    cell of a word with a wall, nothing or one blank stored to the left. -/
def Rel (x : List Bool) (c : Config 6 3) : Prop :=
  Valid x ∧ ∃ L, (L = [] ∨ L = [blank 3]) ∧ c = .running (q .a) (Tape.atR L (x.map sym))

/-- On a word with a wall: the machine halts iff some row ends `1 0 1`. -/
theorem halts_iff (x : List Bool) (hx : Valid x) :
    HaltsFrom machine (q .a) (Tape.ofList (x.map sym)) ↔
      ∃ k, ends101 (iter R110.next k x) = true := by
  unfold HaltsFrom
  rw [halts_iff_iter, tape_ofList]
  refine halts_iff_of_simulation R110.next (step machine) ends101 Config.isHalted Rel
    (isHalted_step machine) ?_ ?_ ?_ ⟨hx, [], .inl rfl, rfl⟩
  · rintro x c ⟨⟨y, a, b, rfl⟩, L, -, rfl⟩ he
    rw [ends101_wall] at he
    have ha : a = true := by cases a <;> simp_all
    have hb : b = false := by cases b <;> simp_all
    subst ha hb
    exact (halts_iff_iter machine _).mp (halts_round y L)
  · rintro x c ⟨-, L, -, rfl⟩ hc
    exact absurd hc (by simp [Config.isHalted])
  · rintro x c ⟨⟨y, a, b, rfl⟩, L, hL, rfl⟩ he
    rw [ends101_wall] at he
    obtain ⟨k, hk, hit⟩ := round_iter (round y a b he L hL) (by simp) (by simp [length_next])
    exact ⟨k, hk, by rw [hit]; exact ⟨Valid.next ⟨y, a, b, rfl⟩, [blank 3], .inr rfl, rfl⟩⟩

/-- `R110H6` is a uniform standard UTM at `(6, 3)` if Rule 110 is universal
    from finite configurations with the halting event `ends101`. -/
def witness (h : Universal ends101) : UniformUTMWitness machine where
  startState := q .a
  encodeTape M q t := Tape.ofList ((h.encode M q t).map sym)
  correct M q t := (halts_iff _ (h.valid M q t)).trans (h.correct M q t)

end R110.H6

/-! ## `R110H4`: halt one round after a row ends `1 0 1` -/

namespace R110.H4

open R110

/-- Standard-format TM (4, 4): `---1RA2RB---_3LD2RA2RC2RC_2LD2RA1RC1RA_0RA1LD2LD---` -/
def machine : TM 4 4 where
  trans q s := match q.val, s.val with
  | 0, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 0, 2 => .step ⟨2, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨3, by omega⟩ .L ⟨3, by omega⟩
  | 1, 1 => .step ⟨2, by omega⟩ .R ⟨0, by omega⟩
  | 1, 2 => .step ⟨2, by omega⟩ .R ⟨2, by omega⟩
  | 1, 3 => .step ⟨2, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨2, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨2, by omega⟩ .R ⟨0, by omega⟩
  | 2, 2 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 3 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 3, 2 => .step ⟨2, by omega⟩ .L ⟨3, by omega⟩
  | _, _ => .halt

/-- A cell: `1` for a `0`, `2` for a `1`. -/
def sym4 : Bool → Fin 4
  | false => ⟨1, by omega⟩
  | true => ⟨2, by omega⟩

/-- A marked wall, a `1` cell: `B` writes it on the blank past the row when
    the row ended `0 1`. -/
abbrev mark : Fin 4 := 3

def q : PS → Fin 4
  | .a => 0
  | .b => 1
  | .c => 2

abbrev qD : Fin 4 := 3

theorem hpass (s : PS) (r : Bool) :
    machine.trans (q s) (sym4 r) = .step (sym4 (s.out r)) .R (q (s.next r)) := by
  cases s <;> cases r <;> rfl

theorem hD (r : Bool) : machine.trans qD (sym4 r) = .step (sym4 r) .L qD := by
  cases r <;> rfl

theorem hDb : machine.trans qD (blank 4) = .step (blank 4) .R (q .a) := rfl

theorem pass_wall (y : List Bool) (a b : Bool) (L : List (Fin 4)) :
    Reaches machine (.running (q .a) (Tape.atR L ((y ++ [a, b, true]).map sym4)))
      (.running (q (((fin .a y).next a).next b |>.next true))
        (Tape.atR ([sym4 ((((fin .a y).next a).next b).out true),
          sym4 (((fin .a y).next a).out b), sym4 ((fin .a y).out a)] ++
          (outs .a y).reverse.map sym4 ++ L) [])) := by
  have h := pass machine sym4 q hpass (y ++ [a, b, true]) .a L []
  rw [List.append_nil] at h
  simpa [outs_append, fin_append, outs, fin, List.reverse_append] using h

/-- A round on a row ending `1 1`, as in `R110F`. -/
theorem round_c (y : List Bool) (a : Bool) (L : List (Fin 4)) (hL : L = [] ∨ L = [blank 4]) :
    Reaches machine (.running (q .a) (Tape.atR L ((y ++ [a, true, true]).map sym4)))
      (.running (q .a) (Tape.atR [blank 4] ((next (y ++ [a, true, true])).map sym4))) := by
  refine (pass_wall y a true L).trans ?_
  rw [next_eq, outs_append, fin_append]
  generalize fin .a y = s
  have hC : ((s.next a).next true).next true = .c := by cases s <;> cases a <;> rfl
  rw [hC]
  refine (Reaches.atR_nil_left machine (q := q .c) (q' := qD) (w := sym4 true) rfl _).trans ?_
  have h3 := home machine sym4 qD (q .a) hD hDb
    (outs .a y ++ [s.out a, (s.next a).out true, ((s.next a).next true).out true])
    L [sym4 true] hL
  simpa [outs, fin, hC, List.reverse_append, List.map_append] using h3

/-- The next row after one ending `0 0 1` ends `0 1 1`. -/
theorem next_b (y : List Bool) :
    next (y ++ [false, false, true]) = (outs .a y ++ [(fin .a y).out false]) ++ [false, true, true] := by
  rw [next_eq, outs_append, fin_append]
  simp [outs, fin]

/-- A round on a row ending `0 0 1`: the pass ends in `B`, which marks the
    new wall. -/
theorem round_b (y : List Bool) (L : List (Fin 4)) (hL : L = [] ∨ L = [blank 4]) :
    Reaches machine (.running (q .a) (Tape.atR L ((y ++ [false, false, true]).map sym4)))
      (.running (q .a) (Tape.atR [blank 4]
        ((outs .a y ++ [(fin .a y).out false]).map sym4 ++ [sym4 false, sym4 true, mark]))) := by
  refine (pass_wall y false false L).trans ?_
  generalize fin .a y = s
  simp only [PS.next_false, PS.a_next_true, PS.a_out]
  refine (Reaches.atR_nil_left machine (q := q .b) (q' := qD) (w := mark) rfl _).trans ?_
  have h3 := home machine sym4 qD (q .a) hD hDb (outs .a y ++ [s.out false, false, true]) L
    [mark] hL
  simpa [List.reverse_append, List.map_append] using h3

/-- A round on a row ending `0 1 1` with its wall marked: `B` reads the
    mark and writes a plain `1`, and the pass ends as in `R110F`. -/
theorem round_m (y : List Bool) (L : List (Fin 4)) (hL : L = [] ∨ L = [blank 4]) :
    Reaches machine (.running (q .a) (Tape.atR L (y.map sym4 ++ [sym4 false, sym4 true, mark])))
      (.running (q .a) (Tape.atR [blank 4] ((next (y ++ [false, true, true])).map sym4))) := by
  have h1 := pass machine sym4 q hpass (y ++ [false, true]) .a L [mark]
  rw [show (y ++ [false, true]).map sym4 ++ [mark] = y.map sym4 ++ [sym4 false, sym4 true, mark]
    by simp] at h1
  have hf : fin .a (y ++ [false, true]) = .b := by rw [fin_append]; simp [fin]
  rw [hf] at h1
  refine h1.trans ?_
  refine (Reaches.atR_right machine (q := q .b) (q' := q .c) (a := mark) (w := sym4 true)
    rfl _ _).trans ?_
  refine (Reaches.atR_nil_left machine (q := q .c) (q' := qD) (w := sym4 true) rfl _).trans ?_
  have h3 := home machine sym4 qD (q .a) hD hDb (outs .a (y ++ [false, true]) ++ [true]) L
    [sym4 true] hL
  have hn : next (y ++ [false, true, true]) = outs .a (y ++ [false, true]) ++ [true, true] := by
    rw [next_eq, show y ++ [false, true, true] = (y ++ [false, true]) ++ [true] by simp,
      outs_append, fin_append (y ++ [false, true]) [true], hf]
    simp [outs, fin]
  rw [hn]
  simpa [List.reverse_append, List.map_append] using h3

/-- A row ending `1 0 1` halts in the next round: the pass ends in `B`, which
    marks the new wall; the new row ends `1 1 1`, so the next pass reads the
    mark in `C`, which writes a `0` and halts in `A` on the blank past it. -/
theorem halts_round (y : List Bool) (L : List (Fin 4)) (hL : L = [] ∨ L = [blank 4]) :
    Halts machine (.running (q .a) (Tape.atR L ((y ++ [true, false, true]).map sym4))) := by
  refine (pass_wall y true false L).halts_of ?_
  generalize fin .a y = s
  simp only [PS.next_false, PS.a_next_true, PS.a_out, PS.next_true_out_false]
  refine (Reaches.atR_nil_left machine (q := q .b) (q' := qD) (w := mark) rfl _).halts_of ?_
  have h3 := home machine sym4 qD (q .a) hD hDb (outs .a y ++ [s.out true, true, true]) L
    [mark] hL
  have e : (outs .a y ++ [s.out true, true, true]).reverse.map sym4 ++ L =
      [sym4 true, sym4 true, sym4 (s.out true)] ++ (outs .a y).reverse.map sym4 ++ L := by simp
  rw [e] at h3
  refine (h3.trans (pass machine sym4 q hpass (outs .a y ++ [s.out true, true, true]) .a
    [blank 4] [mark])).halts_of ?_
  have hf : fin .a (outs .a y ++ [s.out true, true, true]) = .c := by rw [fin_append]; simp [fin]
  rw [hf]
  refine (Reaches.atR_right machine (q := q .c) (q' := q .a) (a := mark) (w := sym4 false)
    rfl _ _).halts_of ?_
  exact ⟨1, step_atR_nil_halt machine (q := q .a) rfl _⟩

/-- How the machine stands at the start of a round: state `A` on the first
    cell of a row with a wall, nothing or one blank stored to the left, and
    the wall marked only if the row ends `0 1 1` (the last row ended
    `0 0 1`). -/
def Rel (x : List Bool) (c : Config 4 4) : Prop :=
  Valid x ∧ ∃ L, (L = [] ∨ L = [blank 4]) ∧
    (c = .running (q .a) (Tape.atR L (x.map sym4)) ∨
      ∃ y, x = y ++ [false, true, true] ∧
        c = .running (q .a) (Tape.atR L (y.map sym4 ++ [sym4 false, sym4 true, mark])))

/-- On a row with a wall: the machine halts iff some row ends `1 0 1`. -/
theorem halts_iff (x : List Bool) (hx : Valid x) :
    HaltsFrom machine (q .a) (Tape.ofList (x.map sym4)) ↔
      ∃ k, ends101 (iter R110.next k x) = true := by
  unfold HaltsFrom
  rw [halts_iff_iter, tape_ofList]
  refine halts_iff_of_simulation R110.next (step machine) ends101 Config.isHalted Rel
    (isHalted_step machine) ?_ ?_ ?_ ⟨hx, [], .inl rfl, .inl rfl⟩
  · rintro x c ⟨hx, L, hL, rfl | ⟨z, rfl, rfl⟩⟩ he
    · obtain ⟨y, a, b, rfl⟩ := hx
      rw [ends101_wall] at he
      have ha : a = true := by cases a <;> simp_all
      have hb : b = false := by cases b <;> simp_all
      subst ha hb
      exact (halts_iff_iter machine _).mp (halts_round y L hL)
    · rw [ends101_wall] at he
      exact absurd he (by decide)
  · rintro x c ⟨-, L, -, rfl | ⟨z, -, rfl⟩⟩ hc <;> exact absurd hc (by simp [Config.isHalted])
  · rintro x c ⟨hx, L, hL, rfl | ⟨z, rfl, rfl⟩⟩ he
    · obtain ⟨y, a, b, rfl⟩ := hx
      rw [ends101_wall] at he
      cases b with
      | true =>
        obtain ⟨k, hk, hit⟩ := round_iter (round_c y a L hL) (by simp) (by simp [length_next])
        exact ⟨k, hk, by
          rw [hit]; exact ⟨Valid.next ⟨y, a, true, rfl⟩, [blank 4], .inr rfl, .inl rfl⟩⟩
      | false =>
        have ha : a = false := by cases a <;> simp_all
        subst ha
        obtain ⟨k, hk, hit⟩ := round_iter (round_b y L hL) (by simp) (by simp [length_outs])
        exact ⟨k, hk, by
          rw [hit]
          exact ⟨Valid.next ⟨y, false, false, rfl⟩, [blank 4], .inr rfl, .inr ⟨_, next_b y, rfl⟩⟩⟩
    · obtain ⟨k, hk, hit⟩ := round_iter (round_m z L hL) (by simp) (by simp [length_next])
      exact ⟨k, hk, by rw [hit]; exact ⟨hx.next, [blank 4], .inr rfl, .inl rfl⟩⟩

/-- `R110H4` is a uniform standard UTM at `(4, 4)` if Rule 110 is universal
    from finite configurations with the halting event `ends101`. -/
def witness (h : Universal ends101) : UniformUTMWitness machine where
  startState := q .a
  encodeTape M q t := Tape.ofList ((h.encode M q t).map sym4)
  correct M q t := (halts_iff _ (h.valid M q t)).trans (h.correct M q t)

end R110.H4

end Utmost
