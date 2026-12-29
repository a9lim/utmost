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

`Universal E` is the statement this machine needs from the cellular
automaton side: a computable encoding of every binary Turing machine with
its input as such a word, with `M` halting iff some later row satisfies
`E`. `H6.witness` turns `Universal ends101` into a `UniformUTMWitness` at
`(6, 3)`. Whether Rule 110 has such an encoding is open;
`universality/rule110-halt.md` has what is known about it and why `ends101`
is the event (a wall ends `1 0 1` exactly when it has left the period-3
wall class, which it cannot re-enter).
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

theorem sym_ne_blank (r : Bool) : sym r ≠ blank 3 := by cases r <;> decide

/-- The pass to the right, for any table with `R110F`'s pass entries. -/
theorem pass {m : Nat} (M : TM m 3) (q : PS → Fin m)
    (hpass : ∀ s r, M.trans (q s) (sym r) = .step (sym (s.out r)) .R (q (s.next r)))
    (x : List Bool) : ∀ (s : PS) (L R : List (Fin 3)),
    Reaches M (.running (q s) (Tape.atR L (x.map sym ++ R)))
      (.running (q (fin s x)) (Tape.atR ((outs s x).reverse.map sym ++ L) R)) := by
  induction x with
  | nil => intro s L R; exact Reaches.refl M _
  | cons r rs ih =>
    intro s L R
    refine (Reaches.atR_right M (hpass s r) L _).trans ?_
    have := ih (s.next r) (sym (s.out r) :: L) R
    simpa [outs, fin, List.map_append] using this

/-- The walk back to the left end and the turn into `A`, from a tape whose
    left end has no blank stored or one. -/
theorem home {m : Nat} (M : TM m 3) (qD qA : Fin m)
    (hD : ∀ r, M.trans qD (sym r) = .step (sym r) .L qD)
    (hDb : M.trans qD (blank 3) = .step (blank 3) .R qA)
    (xs : List Bool) (L R : List (Fin 3)) (hL : L = [] ∨ L = [blank 3]) :
    Reaches M (.running qD (Tape.atL (xs.reverse.map sym ++ L) R))
      (.running qA (Tape.atR [blank 3] (xs.map sym ++ R))) := by
  have hloop : (xs.reverse.map sym).all (M.loops .L qD) = true := by
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha
    simp [TM.loops, hD r]
  have hw : ∀ r, M.write qD (sym r) = sym r := fun r => by simp [TM.write, hD r]
  refine (Reaches.sweepL M qD _ hloop L R).trans ?_
  have hend : Tape.atL L (xs.map sym ++ R) = Tape.atR [] (blank 3 :: (xs.map sym ++ R)) := by
    rcases hL with rfl | rfl <;> rfl
  have hmap : (xs.reverse.map sym).reverse.map (M.write qD) = xs.map sym := by
    simp [List.map_reverse, Function.comp_def, hw]
  rw [hmap, hend]
  exact Reaches.atR_right M hDb [] _

theorem tape_ofList (l : List (Fin 3)) : Tape.ofList l = Tape.atR [] l := by
  cases l <;> rfl

/-- The start and the end of a round differ, so a round takes at least one
    step. -/
theorem round_ne {m : Nat} (qA : Fin m) (x : List Bool) (L : List (Fin 3)) :
    (Config.running qA (Tape.atR L (x.map sym)) : Config m 3) ≠
      .running qA (Tape.atR [blank 3] ((next x).map sym)) := by
  intro h
  injection h with _ ht
  have hr := congrArg Tape.right ht
  have hh := congrArg Tape.head ht
  cases x with
  | nil => exact sym_ne_blank false hh.symm
  | cons r rs =>
    have hl := congrArg List.length hr
    have h1 : (Tape.atR L ((r :: rs).map sym)).right.length = rs.length := by
      simp only [Tape.atR, List.map_cons, List.tail_cons, List.length_map]
    have h2 : (Tape.atR [blank 3] ((next (r :: rs)).map sym)).right.length = rs.length + 1 := by
      simp only [Tape.atR, List.length_tail, List.length_map, length_next, List.length_cons]
      omega
    omega

theorem iter_pos_of_reaches {m : Nat} {M : TM m 3} {c c' : Config m 3}
    (h : Reaches M c c') (hne : c ≠ c') : ∃ k, 0 < k ∧ iter (step M) k c = c' :=
  Reaches.iter_pos_of_ne h hne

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
  have h1 := pass machine q hpass x .a L []
  rw [List.append_nil] at h1
  refine h1.trans ?_
  refine (Reaches.atR_nil_left machine (hturn (fin .a x)) _).trans ?_
  have h3 := home machine 3 (q .a) hD hDb (outs .a x) L [sym ((fin .a x).out false)] hL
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
  have h := pass machine q hpass (y ++ [a, b, true]) .a L []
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
    have h3 := home machine qD (q .a) hD hDb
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
    have h3 := home machine qD (q .a) hD hDb (outs .a y ++ [s.out false]) L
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
    obtain ⟨k, hk, hit⟩ := Reaches.iter_pos_of_ne (round y a b he L hL) (round_ne _ _ _)
    exact ⟨k, hk, by rw [hit]; exact ⟨Valid.next ⟨y, a, b, rfl⟩, [blank 3], .inr rfl, rfl⟩⟩

/-- `R110H6` is a uniform standard UTM at `(6, 3)` if Rule 110 is universal
    from finite configurations with the halting event `ends101`. -/
def witness (h : Universal ends101) : UniformUTMWitness machine where
  startState := q .a
  encodeTape M q t := Tape.ofList ((h.encode M q t).map sym)
  correct M q t := (halts_iff _ (h.valid M q t)).trans (h.correct M q t)

end R110.H6

end Utmost
