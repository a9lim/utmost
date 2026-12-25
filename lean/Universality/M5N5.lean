import Utmost.Sweep
import Utmost.NearyWoods

/-!
# A universal Turing machine with 5 states and 5 symbols

The machine `U(5,5)` of T. Neary and D. Woods, *Four small universal Turing
machines* (Fundamenta Informaticae 91, 2009, pp. 105–126), with its table
taken from their Table 8. It simulates bi-tag systems. This file proves that
it is a standard universal Turing machine in the sense of
`Utmost/Universality.lean`: `uniformWitness : UniformUTMWitness machine`, with
the blank tape symbol `0`, a finite tape, one start state, and halting by one
of the machine's halting entries.

## Symbols

The paper's five symbols, in the order used here, are `c` (the blank, `Cc`),
`b` (`Bb`), `δ` (`Dl`), `g` (`Gg`) and `d` (`Dd`). The states `u1, …, u5` are
`A, …, E` of the machine string.

## The code

Let the system have data symbols `0, …, a - 1` and control symbols
`0, …, e - 1`, of which `e - 1` is the halting one. On the tape a symbol is a
run of `b`s (`encSym`):

    data symbol i               b^(4i+3) δ
    control symbol j            b^(4(a + j a))          with no δ after it
    the halting control symbol  b^(4 e a + 3) δ

The tape is, left to right,

    c d   entry (e a - 1)  …  entry 1  entry 0   δ δ δ   d^(2z)   word

with the head on the first cell of the word, in state `u1`. Entry `r` is the
code of a production, numbered as in `Utmost/NearyWoods.lean`: the production
of the data symbol `r` for `r < a`, and `P(j, i)` for `r = a + j a + i`. An
entry is four runs of `d`, each with a `δ` on its left, and of those the ones
nearest the word say what to print: a run of `4k + 2` prints `b^k δ` and
goes on to the next run, and a run of `4k` prints `b^k` and ends the entry
(`entryRuns`). The `d^(2z)` are what is left of the symbols already read;
a fresh tape has `z = 0`. `leftTape` is everything left of the head, written
from the head outwards, and `encWord` is the word. For a system with at least
two control symbols this is the paper's code (Definition 3.1, Equation (4),
Tables 1 to 3) with the symbols numbered from `0`; the `δ` of the paper's
`H = c d δ` is the one on the left of the leftmost entry. `Example` checks it
against the paper's formulas on the paper's Example 2.1.

Counting from the word, there are exactly `4r + 3` cells `δ` to the right of
entry `r`, and `4 e a + 3` on the whole tape. The code of the data symbol `i`
has `4i + 3` cells `b`, and the code of the control symbol `j` followed by
that of the data symbol `i` has `4(a + j a + i) + 3`. So the run of `b`s at
the front of the word, used as a counter, finds its production in both cases,
and the halting symbol's run counts off every `δ` there is.

## One cycle

A cycle starts in `u1` on the first `b` of the word.

1. **Count** (`zigzag`, `stage1`). For each `b` of the run at the front, the
   head writes `g`, goes left to the next `δ`, marks it as `c`, and returns to
   the `g`. Going left `u1` turns `g` into `b` and `c` into `δ`, and going
   right `u2` turns them back, so the cells between the last marked `δ` and
   the head are the *marked zone* `F`, all `g` and `c`. A run of `d` that is
   crossed becomes `g` too. The invariant is `Tape.atR (F ++ runs as ++ Rest)
   (b^|as| ++ R)` in `u1`, where `runs as` are the runs of `d`, each closed
   by its `δ`, still to be counted.
2. **Print** (`toPrint`, `copyB`, `copyDelta`, `printRun`, `prodCopy`). The
   `δ` that closes the run at the front sends the head to the right end,
   where it writes the first `b` of the output, and back to the entry the
   count has reached. The loop invariant is `Tape.atL Rest Mid` in `u3`, with
   `Rest` the unread part of the entry and `Mid`, all `b` and `δ`,
   everything to the right. Four cells `d` are turned into `b` and send the
   head to the right end to write `b` (`copyB`); two cells `d` and a `δ` send
   it to write `δ` (`copyDelta`). Each trip turns `Mid` into `g` and `c` on
   the way out and back into `b` and `δ` on the way home.
3. **Restore** (`evenRun`, `restore`, `finish`). A `δ` read in `u3` turns the
   head around. It goes right turning `b` back into `d`, two at a time in
   `u3` and `u5`. Every run of an entry is even, so every `δ` of the entries
   is read in `u3` and kept. The run at the front of the word is odd, so its
   `δ` is read in `u5`: it becomes `d`, and the machine is in `u1` on the
   next symbol of the word. The entries are as they were, and the symbols
   read have joined the `d`s in front of the word.

On the code of the halting symbol the count marks every `δ`, the head comes
back in `u3` to the `d` at the left end, and `(u5, c)` is a halting entry
(`haltCore`). `cycleCore` and `haltCore` put the stages together for lists of
numbers; `cycleAt` and `haltAt` instantiate them for a bi-tag system, and
`NearyWoods.halts_iff_of_cycles` turns them into `halts_iff`.

## What the proof needs from the system

`BiTag.Normal`, and less than all of it: that the last control symbol is the
only halting one, and that a word is never stuck (`Normal.not_stuck`), so that
a control symbol at the front has a data symbol behind it. `cycleData`,
`cycleCtl` and `halting` are stated without the class. It also asks for words
of at least three symbols and for a second control symbol, and neither is
needed here beyond that. A word of two symbols is read like any other. And
with four `δ` to every entry, as above, the halting symbol's run counts off
every `δ` on the tape whether or not there is an entry for a control symbol.
The encoder of `src/universal/neary_woods.rs` follows Equation (4) to the
letter, which for a system whose only control symbol is the halting one
leaves one `δ` more after `c d`; that is the tape on which its bench sees
this machine go on past the halting symbol.
-/

namespace Utmost

namespace M5N5

open List (replicate)
open NearyWoods (runs runs_nil runs_cons runs_append map_runs all_runs reverse_runs_cons)

/-- Standard-format TM (5, 5): `2LA3LA0RB1LA1LA_1LC3RB0RB3RA3RB_2LC4RE2RC1LC1LE_2LC3RD0RD---1LB_---4RC4RA---1LD` -/
def machine : Utmost.TM 5 5 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨2, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨3, by omega⟩ .L ⟨0, by omega⟩
  | 0, 2 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 0, 3 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 4 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨3, by omega⟩ .R ⟨1, by omega⟩
  | 1, 2 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 1, 3 => .step ⟨3, by omega⟩ .R ⟨0, by omega⟩
  | 1, 4 => .step ⟨3, by omega⟩ .R ⟨1, by omega⟩
  | 2, 0 => .step ⟨2, by omega⟩ .L ⟨2, by omega⟩
  | 2, 1 => .step ⟨4, by omega⟩ .R ⟨4, by omega⟩
  | 2, 2 => .step ⟨2, by omega⟩ .R ⟨2, by omega⟩
  | 2, 3 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 2, 4 => .step ⟨1, by omega⟩ .L ⟨4, by omega⟩
  | 3, 0 => .step ⟨2, by omega⟩ .L ⟨2, by omega⟩
  | 3, 1 => .step ⟨3, by omega⟩ .R ⟨3, by omega⟩
  | 3, 2 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 3 => .halt
  | 3, 4 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 4, 0 => .halt
  | 4, 1 => .step ⟨4, by omega⟩ .R ⟨2, by omega⟩
  | 4, 2 => .step ⟨4, by omega⟩ .R ⟨0, by omega⟩
  | 4, 3 => .halt
  | 4, 4 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | _, _ => .halt

/-! ## Symbols and states -/

/-- `c`, the blank. -/
abbrev Cc : Fin 5 := 0
/-- `b`. -/
abbrev Bb : Fin 5 := 1
/-- `δ`. -/
abbrev Dl : Fin 5 := 2
/-- `g`. -/
abbrev Gg : Fin 5 := 3
/-- `d`. -/
abbrev Dd : Fin 5 := 4

abbrev u1 : Fin 5 := 0
abbrev u2 : Fin 5 := 1
abbrev u3 : Fin 5 := 2
abbrev u4 : Fin 5 := 3
abbrev u5 : Fin 5 := 4

/-- `g` or `c`: the marked zone at rest, and the tape right of the entry being
    printed while the head is on its way out. -/
def isGC (x : Fin 5) : Bool := x == Gg || x == Cc

/-- `b` or `δ`: the word, and the tape right of the entry being printed while
    the head is at the entry. -/
def isBD (x : Fin 5) : Bool := x == Bb || x == Dl

/-- An even number. -/
def isEven (k : Nat) : Bool := k % 2 == 0

theorem isEven_two_mul (k : Nat) : isEven (2 * k) = true := by
  rw [isEven, Nat.mul_mod_right]
  rfl

/-! ## What each state writes -/

theorem write_u1_Cc : machine.write u1 Cc = Dl := rfl
theorem write_u1_Bb : machine.write u1 Bb = Gg := rfl
theorem write_u1_Dl : machine.write u1 Dl = Cc := rfl
theorem write_u1_Gg : machine.write u1 Gg = Bb := rfl
theorem write_u1_Dd : machine.write u1 Dd = Bb := rfl
theorem write_u2_Cc : machine.write u2 Cc = Bb := rfl
theorem write_u2_Bb : machine.write u2 Bb = Gg := rfl
theorem write_u2_Dl : machine.write u2 Dl = Cc := rfl
theorem write_u2_Gg : machine.write u2 Gg = Gg := rfl
theorem write_u2_Dd : machine.write u2 Dd = Gg := rfl
theorem write_u3_Cc : machine.write u3 Cc = Dl := rfl
theorem write_u3_Bb : machine.write u3 Bb = Dd := rfl
theorem write_u3_Dl : machine.write u3 Dl = Dl := rfl
theorem write_u3_Gg : machine.write u3 Gg = Bb := rfl
theorem write_u3_Dd : machine.write u3 Dd = Bb := rfl
theorem write_u4_Cc : machine.write u4 Cc = Dl := rfl
theorem write_u4_Bb : machine.write u4 Bb = Gg := rfl
theorem write_u4_Dl : machine.write u4 Dl = Cc := rfl
theorem write_u4_Dd : machine.write u4 Dd = Bb := rfl
theorem write_u5_Bb : machine.write u5 Bb = Dd := rfl
theorem write_u5_Dl : machine.write u5 Dl = Dd := rfl
theorem write_u5_Dd : machine.write u5 Dd = Bb := rfl

/-- Bring every tape in the context to one normal form: appends nested to the
    right, reversals and maps pushed to the leaves, and the symbols a state
    writes computed. Extra rewrite rules go in the brackets. -/
local macro "tape_nf" "[" rules:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_reverse,
    List.reverse_replicate, List.map_append, List.map_cons, List.map_nil, List.map_reverse,
    List.map_replicate, replicate_append_cons, map_runs,
    write_u1_Cc, write_u1_Bb, write_u1_Dl, write_u1_Gg, write_u1_Dd, write_u2_Cc, write_u2_Bb,
    write_u2_Dl, write_u2_Gg, write_u2_Dd, write_u3_Cc, write_u3_Bb, write_u3_Dl, write_u3_Gg,
    write_u3_Dd, write_u4_Cc, write_u4_Bb, write_u4_Dl, write_u4_Dd, write_u5_Bb, write_u5_Dl,
    write_u5_Dd, $rules,*] at *)

/-- Going out and coming home leaves `b` and `δ` as they were: `u2` and `u4`
    turn them into `g` and `c`, and `u3` turns those back. -/
theorem map_out_home (q : Fin 5) (hq : q = u2 ∨ q = u4) (l : List (Fin 5))
    (h : l.all isBD = true) : (l.map (machine.write q)).map (machine.write u3) = l := by
  rw [List.map_map]
  rcases hq with rfl | rfl <;> exact map_eq_self_of_all h (by decide)

/-! ## Stage one: counting off the run at the front of the word -/

/-- One count. The head takes a `b` from the word, crosses the marked zone `F`
    and the `d`s beyond it to the next `δ`, marks it, and comes back. -/
theorem zigzag (F : List (Fin 5)) (hF : F.all isGC = true) (k : Nat) (Rest R : List (Fin 5)) :
    Reaches machine (.running u1 (Tape.atR (F ++ replicate k Dd ++ Dl :: Rest) (Bb :: R)))
      (.running u1 (Tape.atR (Gg :: F ++ replicate k Gg ++ Cc :: Rest) R)) := by
  have hxs : (F ++ replicate k Dd).all (machine.loops .L u1) = true :=
    all_append_of (all_imp hF (by decide)) (all_replicate_of (by decide) k)
  have hys : ((F ++ replicate k Dd).reverse.map (machine.write u1)).all
      (machine.loops .R u2) = true :=
    all_map_of (all_reverse_of
      (all_append_of (all_imp hF (q := fun x => isGC x || x == Dd) (by decide))
        (all_replicate_of (by decide) k))) (by decide)
  have s1 := Reaches.atR_left machine (q := u1) (a := Bb) (w := Gg) (q' := u1) rfl
    (F ++ replicate k Dd ++ Dl :: Rest) R
  have s2 := Reaches.sweepL machine u1 (F ++ replicate k Dd) hxs (Dl :: Rest) (Gg :: R)
  have s3 := Reaches.atL_right machine (q := u1) (a := Dl) (w := Cc) (q' := u2) rfl Rest
    ((F ++ replicate k Dd).reverse.map (machine.write u1) ++ Gg :: R)
  have s4 := Reaches.sweepR machine u2 ((F ++ replicate k Dd).reverse.map (machine.write u1))
    hys (Cc :: Rest) (Gg :: R)
  have s5 := Reaches.atR_right machine (q := u2) (a := Gg) (w := Gg) (q' := u1) rfl
    (((F ++ replicate k Dd).reverse.map (machine.write u1)).reverse.map (machine.write u2) ++
      Cc :: Rest) R
  have hF' : (F.map (machine.write u1)).map (machine.write u2) = F := by
    rw [List.map_map]
    exact map_eq_self_of_all hF (by decide)
  tape_nf [hF']
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

/-- Stage one. One `b` of the word is spent for each run passed, and the runs
    passed are left as `g` closed by `c`. -/
theorem stage1 (as : List Nat) (F : List (Fin 5)) (hF : F.all isGC = true)
    (Rest R : List (Fin 5)) :
    Reaches machine
      (.running u1 (Tape.atR (F ++ runs Dd Dl as ++ Rest) (replicate as.length Bb ++ R)))
      (.running u1 (Tape.atR (replicate as.length Gg ++ F ++ runs Gg Cc as ++ Rest) R)) := by
  induction as generalizing F with
  | nil => exact Reaches.refl _ _
  | cons k as ih =>
    have s1 := zigzag F hF k (runs Dd Dl as ++ Rest) (replicate as.length Bb ++ R)
    have hF' : (Gg :: F ++ replicate k Gg ++ [Cc]).all isGC = true :=
      all_append_of (all_append_of (all_cons_of (by decide) hF) (all_replicate_of (by decide) k))
        (by decide)
    have s2 := ih (Gg :: F ++ replicate k Gg ++ [Cc]) hF'
    simp only [runs_cons, List.length_cons, List.replicate_succ, List.append_assoc,
      List.cons_append, List.nil_append, replicate_append_cons] at s1 s2 ⊢
    exact s1.trans s2

/-! ## Stage two: printing the production -/

/-- From the end of stage one to the printing loop. The `δ` that closes the
    run at the front sends the head to the right end, where it prints the
    first `b`, and back across the word and the marked zone to the entry. -/
theorem toPrint (F : List (Fin 5)) (hF : F.all isGC = true) (R : List (Fin 5))
    (hR : R.all isBD = true) (Rest : List (Fin 5)) :
    Reaches machine (.running u1 (Tape.atR (F ++ Rest) (Dl :: R)))
      (.running u3 (Tape.atL Rest ((F.map (machine.write u3)).reverse ++ Dl :: R ++ [Bb]))) := by
  have s1 := Reaches.atR_right machine (q := u1) (a := Dl) (w := Cc) (q' := u2) rfl (F ++ Rest) R
  have s2 := Reaches.sweepR machine u2 R (all_imp hR (by decide)) (Cc :: (F ++ Rest)) []
  have s3 := Reaches.atR_nil_left machine (q := u2) (w := Bb) (q' := u3) rfl
    (R.reverse.map (machine.write u2) ++ Cc :: (F ++ Rest))
  have hxs : (R.reverse.map (machine.write u2) ++ Cc :: F).all (machine.loops .L u3) = true :=
    all_append_of (all_map_of (all_reverse_of hR) (by decide))
      (all_cons_of (by decide) (all_imp hF (by decide)))
  have s4 := Reaches.sweepL machine u3 (R.reverse.map (machine.write u2) ++ Cc :: F) hxs Rest [Bb]
  have h := map_out_home u2 (Or.inl rfl) R hR
  tape_nf [h]
  exact s1.trans (s2.trans (s3.trans s4))

/-- Print one `b`: four cells `d` of the entry become `b`, and the head goes
    to the right end, writes a `b` there and comes back. -/
theorem copyB (Mid : List (Fin 5)) (hMid : Mid.all isBD = true) (Rest : List (Fin 5)) :
    Reaches machine (.running u3 (Tape.atL (Dd :: Dd :: Dd :: Dd :: Rest) Mid))
      (.running u3 (Tape.atL Rest (Bb :: Bb :: Bb :: Bb :: Mid ++ [Bb]))) := by
  have s1 := Reaches.atL_left machine (q := u3) (a := Dd) (w := Bb) (q' := u5) rfl
    (Dd :: Dd :: Dd :: Rest) Mid
  have s2 := Reaches.atL_left machine (q := u5) (a := Dd) (w := Bb) (q' := u4) rfl
    (Dd :: Dd :: Rest) (Bb :: Mid)
  have s3 := Reaches.atL_left machine (q := u4) (a := Dd) (w := Bb) (q' := u2) rfl
    (Dd :: Rest) (Bb :: Bb :: Mid)
  have s4 := Reaches.atL_right machine (q := u2) (a := Dd) (w := Gg) (q' := u2) rfl Rest
    (Bb :: Bb :: Bb :: Mid)
  have h5 : (Bb :: Bb :: Bb :: Mid).all (machine.loops .R u2) = true :=
    all_cons_of (by decide) (all_cons_of (by decide) (all_cons_of (by decide)
      (all_imp hMid (by decide))))
  have s5 := Reaches.sweepR machine u2 (Bb :: Bb :: Bb :: Mid) h5 (Gg :: Rest) []
  have s6 := Reaches.atR_nil_left machine (q := u2) (w := Bb) (q' := u3) rfl
    ((Bb :: Bb :: Bb :: Mid).reverse.map (machine.write u2) ++ Gg :: Rest)
  have h7 : ((Bb :: Bb :: Bb :: Mid).reverse.map (machine.write u2) ++ [Gg]).all
      (machine.loops .L u3) = true :=
    all_append_of (all_map_of (all_reverse_of (all_cons_of (by decide) (all_cons_of (by decide)
      (all_cons_of (by decide) hMid)))) (by decide)) (by decide)
  have s7 := Reaches.sweepL machine u3
    ((Bb :: Bb :: Bb :: Mid).reverse.map (machine.write u2) ++ [Gg]) h7 Rest [Bb]
  have h := map_out_home u2 (Or.inl rfl) Mid hMid
  tape_nf [h]
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))

theorem replicate_four_mul_succ {α : Type} (k : Nat) (x : α) :
    replicate (4 * (k + 1)) x = x :: x :: x :: x :: replicate (4 * k) x := by
  rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by omega]
  simp only [List.replicate_succ]

theorem replicate_two_mul_succ {α : Type} (k : Nat) (x : α) :
    replicate (2 * (k + 1)) x = x :: x :: replicate (2 * k) x := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
  simp only [List.replicate_succ]

/-- Print a run of `b`s, four cells of the entry for each. -/
theorem copyBs (k : Nat) (Mid : List (Fin 5)) (hMid : Mid.all isBD = true)
    (Rest : List (Fin 5)) :
    Reaches machine (.running u3 (Tape.atL (replicate (4 * k) Dd ++ Rest) Mid))
      (.running u3 (Tape.atL Rest (replicate (4 * k) Bb ++ Mid ++ replicate k Bb))) := by
  induction k generalizing Mid with
  | zero =>
    simp only [Nat.mul_zero, List.replicate_zero, List.nil_append, List.append_nil]
    exact Reaches.refl _ _
  | succ k ih =>
    have s1 := copyB Mid hMid (replicate (4 * k) Dd ++ Rest)
    have hMid' : (Bb :: Bb :: Bb :: Bb :: Mid ++ [Bb]).all isBD = true :=
      all_append_of (all_cons_of (by decide) (all_cons_of (by decide) (all_cons_of (by decide)
        (all_cons_of (by decide) hMid)))) (by decide)
    have s2 := ih (Bb :: Bb :: Bb :: Bb :: Mid ++ [Bb]) hMid'
    simp only [replicate_four_mul_succ, List.replicate_succ] at s1 s2 ⊢
    tape_nf []
    exact s1.trans s2

/-- Print a `δ`: two cells `d` and the `δ` that closes their run send the head
    to the right end to write a `δ`. -/
theorem copyDelta (Mid : List (Fin 5)) (hMid : Mid.all isBD = true) (Rest : List (Fin 5)) :
    Reaches machine (.running u3 (Tape.atL (Dd :: Dd :: Dl :: Rest) Mid))
      (.running u3 (Tape.atL Rest (Dl :: Bb :: Bb :: Mid ++ [Dl]))) := by
  have s1 := Reaches.atL_left machine (q := u3) (a := Dd) (w := Bb) (q' := u5) rfl
    (Dd :: Dl :: Rest) Mid
  have s2 := Reaches.atL_left machine (q := u5) (a := Dd) (w := Bb) (q' := u4) rfl
    (Dl :: Rest) (Bb :: Mid)
  have s3 := Reaches.atL_right machine (q := u4) (a := Dl) (w := Cc) (q' := u4) rfl Rest
    (Bb :: Bb :: Mid)
  have h4 : (Bb :: Bb :: Mid).all (machine.loops .R u4) = true :=
    all_cons_of (by decide) (all_cons_of (by decide) (all_imp hMid (by decide)))
  have s4 := Reaches.sweepR machine u4 (Bb :: Bb :: Mid) h4 (Cc :: Rest) []
  have s5 := Reaches.atR_nil_left machine (q := u4) (w := Dl) (q' := u3) rfl
    ((Bb :: Bb :: Mid).reverse.map (machine.write u4) ++ Cc :: Rest)
  have h6 : ((Bb :: Bb :: Mid).reverse.map (machine.write u4) ++ [Cc]).all
      (machine.loops .L u3) = true :=
    all_append_of (all_map_of (all_reverse_of (all_cons_of (by decide) (all_cons_of (by decide)
      hMid))) (by decide)) (by decide)
  have s6 := Reaches.sweepL machine u3
    ((Bb :: Bb :: Mid).reverse.map (machine.write u4) ++ [Cc]) h6 Rest [Dl]
  have h := map_out_home u4 (Or.inr rfl) Mid hMid
  tape_nf [h]
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))

/-- A run of `4k + 2` cells `d` and its `δ` print `b^k δ`. -/
theorem printRun (k : Nat) (Mid : List (Fin 5)) (hMid : Mid.all isBD = true)
    (Rest : List (Fin 5)) :
    Reaches machine (.running u3 (Tape.atL (replicate (4 * k + 2) Dd ++ Dl :: Rest) Mid))
      (.running u3 (Tape.atL Rest
        (Dl :: replicate (4 * k + 2) Bb ++ Mid ++ replicate k Bb ++ [Dl]))) := by
  have s1 := copyBs k Mid hMid (Dd :: Dd :: Dl :: Rest)
  have hMid' : (replicate (4 * k) Bb ++ Mid ++ replicate k Bb).all isBD = true :=
    all_append_of (all_append_of (all_replicate_of (by decide) _) hMid)
      (all_replicate_of (by decide) _)
  have s2 := copyDelta (replicate (4 * k) Bb ++ Mid ++ replicate k Bb) hMid' Rest
  simp only [List.replicate_succ] at s1 s2 ⊢
  tape_nf []
  exact s1.trans s2

/-- Stage two for a whole entry: runs of `4k + 2` for the `k` in `ks`, then a
    run of `4 k0`. It prints `b^k δ` for each `k` and then `b^k0`. -/
theorem prodCopy (ks : List Nat) (k0 : Nat) (Mid : List (Fin 5)) (hMid : Mid.all isBD = true)
    (Rest : List (Fin 5)) :
    Reaches machine
      (.running u3 (Tape.atL
        (runs Dd Dl (ks.map fun k => 4 * k + 2) ++ replicate (4 * k0) Dd ++ Rest) Mid))
      (.running u3 (Tape.atL Rest
        (replicate (4 * k0) Bb ++ (runs Bb Dl (ks.map fun k => 4 * k + 2)).reverse ++ Mid ++
          runs Bb Dl ks ++ replicate k0 Bb))) := by
  induction ks generalizing Mid with
  | nil =>
    have s1 := copyBs k0 Mid hMid Rest
    simp only [List.map_nil, runs_nil, List.reverse_nil, List.nil_append, List.append_nil,
      List.append_assoc] at s1 ⊢
    exact s1
  | cons k ks ih =>
    have s1 := printRun k Mid hMid
      (runs Dd Dl (ks.map fun k => 4 * k + 2) ++ replicate (4 * k0) Dd ++ Rest)
    have hMid' : (Dl :: replicate (4 * k + 2) Bb ++ Mid ++ replicate k Bb ++ [Dl]).all isBD =
        true :=
      all_append_of (all_append_of (all_append_of
        (all_cons_of (by decide) (all_replicate_of (by decide) _)) hMid)
        (all_replicate_of (by decide) _)) (by decide)
    have s2 := ih (Dl :: replicate (4 * k + 2) Bb ++ Mid ++ replicate k Bb ++ [Dl]) hMid'
    simp only [List.map_cons, runs_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.reverse_append, List.reverse_cons, List.reverse_replicate] at s1 s2 ⊢
    exact s1.trans s2

/-! ## Stage three: restoring the entries -/

/-- An even run of `b` goes back to `d`, and the head is in `u3` again. -/
theorem evenRun (k : Nat) (L R : List (Fin 5)) :
    Reaches machine (.running u3 (Tape.atR L (replicate (2 * k) Bb ++ R)))
      (.running u3 (Tape.atR (replicate (2 * k) Dd ++ L) R)) := by
  induction k generalizing L with
  | zero => exact Reaches.refl _ _
  | succ k ih =>
    have s1 := Reaches.atR_right machine (q := u3) (a := Bb) (w := Dd) (q' := u5) rfl L
      (Bb :: (replicate (2 * k) Bb ++ R))
    have s2 := Reaches.atR_right machine (q := u5) (a := Bb) (w := Dd) (q' := u3) rfl (Dd :: L)
      (replicate (2 * k) Bb ++ R)
    have s3 := ih (Dd :: Dd :: L)
    simp only [replicate_two_mul_succ, List.cons_append, replicate_append_cons] at s1 s2 s3 ⊢
    exact s1.trans (s2.trans s3)

/-- Stage three across the entries: even runs of `b`, each after its `δ`, go
    back to `d`, and every `δ` is read in `u3` and kept. -/
theorem restore (as : List Nat) (has : as.all isEven = true) (L R : List (Fin 5)) :
    Reaches machine (.running u3 (Tape.atR L ((runs Bb Dl as).reverse ++ R)))
      (.running u3 (Tape.atR (runs Dd Dl as ++ L) R)) := by
  induction as generalizing R with
  | nil => exact Reaches.refl _ _
  | cons x as ih =>
    rw [List.all_cons, Bool.and_eq_true] at has
    obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k := ⟨x / 2, by
      have h := has.1
      simp only [isEven, beq_iff_eq] at h
      omega⟩
    have s1 := ih has.2 (Dl :: (replicate (2 * k) Bb ++ R))
    have s2 := Reaches.atR_right machine (q := u3) (a := Dl) (w := Dl) (q' := u3) rfl
      (runs Dd Dl as ++ L) (replicate (2 * k) Bb ++ R)
    have s3 := evenRun k (Dl :: (runs Dd Dl as ++ L)) R
    rw [reverse_runs_cons, runs_cons]
    simp only [List.append_assoc, List.cons_append] at s1 s2 s3 ⊢
    exact s1.trans (s2.trans s3)

/-- The end of stage three. The run at the front of the word is odd, so its
    `δ` is read in `u5`: it becomes a `d`, and the next cycle starts on the
    cell after it. -/
theorem finish (k : Nat) (L R : List (Fin 5)) :
    Reaches machine (.running u3 (Tape.atR L (replicate (2 * k + 1) Bb ++ Dl :: R)))
      (.running u1 (Tape.atR (replicate (2 * k + 1 + 1) Dd ++ L) R)) := by
  have s1 := evenRun k L (Bb :: Dl :: R)
  have s2 := Reaches.atR_right machine (q := u3) (a := Bb) (w := Dd) (q' := u5) rfl
    (replicate (2 * k) Dd ++ L) (Dl :: R)
  have s3 := Reaches.atR_right machine (q := u5) (a := Dl) (w := Dd) (q' := u1) rfl
    (Dd :: (replicate (2 * k) Dd ++ L)) R
  simp only [List.replicate_succ, List.cons_append, replicate_append_cons] at s1 s2 s3 ⊢
  exact s1.trans (s2.trans s3)

/-! ## One cycle, on lists -/

/-- A whole cycle. The runs `as` are counted off against the run of `b`s at
    the front of the word, the entry behind them is printed at the right end,
    and everything is restored. The cells of the symbols read have become
    `d`s in front of the entries. -/
theorem cycleCore (as ks : List Nat) (k0 r : Nat) (has : as.all isEven = true)
    (hlen : as.length = 2 * r + 1) (Rest R : List (Fin 5)) (hR : R.all isBD = true) :
    Reaches machine
      (.running u1 (Tape.atR
        (runs Dd Dl as ++ (runs Dd Dl ((ks.map fun k => 4 * k + 2) ++ [4 * k0]) ++ Rest))
        (replicate as.length Bb ++ Dl :: R)))
      (.running u1 (Tape.atR
        (replicate (as.length + 1) Dd ++
          (runs Dd Dl as ++ (runs Dd Dl ((ks.map fun k => 4 * k + 2) ++ [4 * k0]) ++ Rest)))
        (R ++ Bb :: (runs Bb Dl ks ++ replicate k0 Bb)))) := by
  have hF : (replicate as.length Gg ++ runs Gg Cc as).all isGC = true :=
    all_append_of (all_replicate_of (by decide) _)
      (all_runs (p := isGC) (x := Gg) (mk := Cc) (by decide) (by decide) as)
  have hMid : (((replicate as.length Gg ++ runs Gg Cc as).map (machine.write u3)).reverse ++
      Dl :: R ++ [Bb]).all isBD = true :=
    all_append_of (all_append_of (all_reverse_of (all_map_of hF (by decide)))
      (all_cons_of (by decide) hR)) (by decide)
  have hks : ((ks.map fun k => 4 * k + 2) ++ [4 * k0]).all isEven = true := by
    rw [List.all_eq_true]
    intro x hx
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
    simp only [isEven, beq_iff_eq]
    rcases hx with ⟨k, _, rfl⟩ | rfl <;> omega
  have s1 := stage1 as [] rfl (runs Dd Dl ((ks.map fun k => 4 * k + 2) ++ [4 * k0]) ++ Rest)
    (Dl :: R)
  have s2 := toPrint (replicate as.length Gg ++ runs Gg Cc as) hF R hR
    (runs Dd Dl ((ks.map fun k => 4 * k + 2) ++ [4 * k0]) ++ Rest)
  have s3 := prodCopy ks k0 _ hMid (Dl :: Rest)
  have s4 := restore (as ++ ((ks.map fun k => 4 * k + 2) ++ [4 * k0])) (all_append_of has hks)
    Rest (replicate as.length Bb ++ Dl :: (R ++ Bb :: (runs Bb Dl ks ++ replicate k0 Bb)))
  have s5 := finish r
    (runs Dd Dl (as ++ ((ks.map fun k => 4 * k + 2) ++ [4 * k0])) ++ Rest)
    (R ++ Bb :: (runs Bb Dl ks ++ replicate k0 Bb))
  rw [← hlen] at s5
  simp only [runs_append, runs_cons, runs_nil, Tape.atL_cons] at s1 s2 s3 s4 s5 ⊢
  tape_nf []
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

/-- A cycle on the code of the halting symbol: the count marks every `δ`, and
    the machine halts at the left end of the tape. -/
theorem haltCore (as : List Nat) (R : List (Fin 5)) (hR : R.all isBD = true) :
    Halts machine
      (.running u1 (Tape.atR (runs Dd Dl as ++ [Dd, Cc]) (replicate as.length Bb ++ Dl :: R))) := by
  have hF : (replicate as.length Gg ++ runs Gg Cc as).all isGC = true :=
    all_append_of (all_replicate_of (by decide) _)
      (all_runs (p := isGC) (x := Gg) (mk := Cc) (by decide) (by decide) as)
  have s1 := stage1 as [] rfl [Dd, Cc] (Dl :: R)
  have s2 := toPrint (replicate as.length Gg ++ runs Gg Cc as) hF R hR [Dd, Cc]
  have s3 := Reaches.atL_left machine (q := u3) (a := Dd) (w := Bb) (q' := u5) rfl [Cc]
    (((replicate as.length Gg ++ runs Gg Cc as).map (machine.write u3)).reverse ++ Dl :: R ++ [Bb])
  have s4 := step_atL_halt machine (q := u5) (a := Cc) rfl []
    (Bb :: (((replicate as.length Gg ++ runs Gg Cc as).map (machine.write u3)).reverse ++
      Dl :: R ++ [Bb]))
  tape_nf []
  exact (s1.trans (s2.trans (s3.trans (Reaches.of_step rfl)))).halts s4

/-! ## The code of a bi-tag system -/

/-- What the entry of the data symbol `i` prints: `b^(4i+2) δ`, which with the
    `b` every cycle prints first is the code of `i`. -/
def dataKs (i : Nat) : List Nat × Nat := ([4 * i + 2], 0)

/-- What the entry of a production prints after the first `b`, as the lengths
    of the runs of `b` that are closed by a `δ` and the length of the last
    run, which is not. -/
def ctlKs (a e : Nat) : Option (BiTag.Prod (Fin a) (Fin e)) → List Nat × Nat
  | none => ([], 0)
  | some (.one k m) =>
    if m.val + 1 = e then ([4 * k.val + 2, 4 * (e * a) + 3], 0)
    else ([4 * k.val + 2], 4 * (a + m.val * a))
  | some (.two v k m) =>
    if m.val + 1 = e then ([4 * v.val + 2, 4 * k.val + 3, 4 * (e * a) + 3], 0)
    else ([4 * v.val + 2, 4 * k.val + 3], 4 * (a + m.val * a))

/-- The runs of `d` of an entry, the nearest to the word first: `4k + 2` for
    each run of `b` to print with a `δ`, `4 k0` for the last run, and empty
    runs up to four. -/
def entryRuns (p : List Nat × Nat) : List Nat :=
  (p.1.map fun k => 4 * k + 2) ++ 4 * p.2 :: replicate (3 - p.1.length) 0

/-- The code of a symbol of the word. -/
def encSym (a e : Nat) : BiTag.Sym (Fin a) (Fin e) → List (Fin 5)
  | .a i => replicate (4 * i.val + 3) Bb ++ [Dl]
  | .e j =>
    if j.val + 1 = e then replicate (4 * (e * a) + 3) Bb ++ [Dl]
    else replicate (4 * (a + j.val * a)) Bb

/-- The code of a word. -/
def encWord {a e : Nat} (w : List (BiTag.Sym (Fin a) (Fin e))) : List (Fin 5) :=
  w.flatMap (encSym a e)

theorem encWord_cons {a e : Nat} (x : BiTag.Sym (Fin a) (Fin e))
    (w : List (BiTag.Sym (Fin a) (Fin e))) : encWord (x :: w) = encSym a e x ++ encWord w := by
  simp [encWord]

theorem encWord_append {a e : Nat} (u w : List (BiTag.Sym (Fin a) (Fin e))) :
    encWord (u ++ w) = encWord u ++ encWord w := by
  simp [encWord]

/-- The run at the front of a word that starts with a data symbol. -/
theorem encWord_data {a e : Nat} (i : Fin a) (rest : List (BiTag.Sym (Fin a) (Fin e))) :
    encWord (.a i :: rest) = replicate (4 * i.val + 3) Bb ++ Dl :: encWord rest := by
  simp [encWord_cons, encSym]

/-- The run at the front of a word that starts with a control symbol that has
    productions: its code and that of the data symbol behind it make one run,
    which counts to the entry of their production. -/
theorem encWord_ctl {a e : Nat} (j : Fin e) (hj : j.val + 1 ≠ e) (i : Fin a)
    (rest : List (BiTag.Sym (Fin a) (Fin e))) :
    encWord (.e j :: .a i :: rest) =
      replicate (4 * (a + j.val * a + i.val) + 3) Bb ++ Dl :: encWord rest := by
  have h1 : replicate (4 * (a + j.val * a + i.val) + 3) Bb =
      replicate (4 * (a + j.val * a)) Bb ++ replicate (4 * i.val + 3) Bb := by
    rw [List.replicate_append_replicate]
    congr 1
    omega
  rw [h1]
  simp only [encWord_cons, encSym, hj, ↓reduceIte, List.append_assoc, List.cons_append,
    List.nil_append]

/-- The run at the front of a word that starts with the halting symbol. -/
theorem encWord_halt {a e : Nat} (j : Fin e) (hj : j.val + 1 = e)
    (rest : List (BiTag.Sym (Fin a) (Fin e))) :
    encWord (.e j :: rest) = replicate (4 * (e * a) + 3) Bb ++ Dl :: encWord rest := by
  simp [encWord_cons, encSym, hj]

theorem all_encSym {a e : Nat} (x : BiTag.Sym (Fin a) (Fin e)) :
    (encSym a e x).all isBD = true := by
  cases x with
  | a i => exact all_append_of (all_replicate_of (by decide) _) (by decide)
  | e j =>
    by_cases h : j.val + 1 = e
    · simp only [encSym, h, ↓reduceIte]
      exact all_append_of (all_replicate_of (by decide) _) (by decide)
    · simp only [encSym, h, ↓reduceIte]
      exact all_replicate_of (p := isBD) (by decide) _

theorem all_encWord {a e : Nat} (w : List (BiTag.Sym (Fin a) (Fin e))) :
    (encWord w).all isBD = true := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [encWord_cons]
    exact all_append_of (all_encSym x) ih

/-- With the `b` every cycle prints first, the entry of a data symbol prints
    the code of that symbol. -/
theorem print_data {a e : Nat} (i : Fin a) :
    Bb :: (runs Bb Dl (dataKs i.val).1 ++ replicate (dataKs i.val).2 Bb) =
      encWord [(.a i : BiTag.Sym (Fin a) (Fin e))] := by
  simp [dataKs, runs_cons, runs_nil, encWord, encSym, List.replicate_succ]

/-- With the `b` every cycle prints first, the entry of a production prints
    the code of the word the production appends. -/
theorem print_ctl {a e : Nat} (p : BiTag.Prod (Fin a) (Fin e)) :
    Bb :: (runs Bb Dl (ctlKs a e (some p)).1 ++ replicate (ctlKs a e (some p)).2 Bb) =
      encWord p.word := by
  cases p with
  | one k m =>
    by_cases h : m.val + 1 = e <;>
      simp [ctlKs, h, runs_cons, runs_nil, encWord, encSym, BiTag.Prod.word, BiTag.Prod.data,
        BiTag.Prod.next, List.replicate_succ]
  | two v k m =>
    by_cases h : m.val + 1 = e <;>
      simp [ctlKs, h, runs_cons, runs_nil, encWord, encSym, BiTag.Prod.word, BiTag.Prod.data,
        BiTag.Prod.next, List.replicate_succ]

theorem length_entryRuns (p : List Nat × Nat) (h : p.1.length ≤ 3) :
    (entryRuns p).length = 4 := by
  simp only [entryRuns, List.length_append, List.length_map, List.length_cons,
    List.length_replicate]
  omega

theorem all_entryRuns (p : List Nat × Nat) : (entryRuns p).all isEven = true := by
  rw [List.all_eq_true]
  intro x hx
  simp only [entryRuns, List.mem_append, List.mem_map, List.mem_cons, List.mem_replicate] at hx
  simp only [isEven, beq_iff_eq]
  rcases hx with ⟨k, _, rfl⟩ | rfl | ⟨_, rfl⟩ <;> omega

section Encoding

variable {a e : Nat} (B : BiTag (Fin a) (Fin e))

/-- What entry `r` prints. -/
def entryKs (r : Nat) : List Nat × Nat := NearyWoods.entry B dataKs (ctlKs a e) r

theorem length_entryKs (r : Nat) : (entryKs B r).1.length ≤ 3 := by
  unfold entryKs NearyWoods.entry
  split
  · exact Nat.le_of_ble_eq_true rfl
  · generalize NearyWoods.prodAt B ((r - a) / a) ((r - a) % a) = p
    match p with
    | none => exact Nat.le_of_ble_eq_true rfl
    | some (.one k m) => by_cases h : m.val + 1 = e <;> simp [ctlKs, h]
    | some (.two v k m) => by_cases h : m.val + 1 = e <;> simp [ctlKs, h]

/-- The runs of entries `0, …, r - 1`, the nearest to the word first. -/
def tailAs (r : Nat) : List Nat := NearyWoods.table (fun r => entryRuns (entryKs B r)) r

theorem length_tailAs (r : Nat) : (tailAs B r).length = 4 * r :=
  NearyWoods.length_table _ 4 (fun r => length_entryRuns _ (length_entryKs B r)) r

theorem all_tailAs (r : Nat) : (tailAs B r).all isEven = true :=
  NearyWoods.all_table _ (fun _ => all_entryRuns _) r

/-- Everything left of the word, nearest cell first: `2z` cells of `d` left by
    the symbols already read, the three `δ` in front of the entries, the
    entries, and `d` and `c` at the left end. -/
def leftTape (z : Nat) : List (Fin 5) :=
  runs Dd Dl (2 * z :: 0 :: 0 :: tailAs B (e * a)) ++ [Dd, Cc]

/-- The configuration at the start of a cycle: state `u1` on the first cell of
    the code of the word. -/
def startCfg (z : Nat) (w : List (BiTag.Sym (Fin a) (Fin e))) : Config 5 5 :=
  .running u1 (Tape.atR (leftTape B z) (encWord w))

/-- The tape for a bi-tag system and a start word. -/
def encodeTape (w : List (BiTag.Sym (Fin a) (Fin e))) : Tape 5 :=
  Tape.atR (leftTape B 0) (encWord w)

theorem replicate_append_leftTape (k z : Nat) :
    replicate (2 * k) Dd ++ leftTape B z = leftTape B (k + z) := by
  simp only [leftTape, runs_cons, ← List.append_assoc, List.replicate_append_replicate]
  rw [show 2 * k + 2 * z = 2 * (k + z) by omega]

/-- A cycle on a word whose front run counts to entry `r`: the entry is
    printed at the right end, and the cells of the run join the `d`s. -/
theorem cycleAt (z r : Nat) (hr : r < e * a) (R : List (Fin 5)) (hR : R.all isBD = true) :
    Reaches machine
      (.running u1 (Tape.atR (leftTape B z) (replicate (4 * r + 3) Bb ++ Dl :: R)))
      (.running u1 (Tape.atR (leftTape B (2 * r + 2 + z))
        (R ++ Bb :: (runs Bb Dl (entryKs B r).1 ++ replicate (entryKs B r).2 Bb)))) := by
  obtain ⟨T, hT⟩ := NearyWoods.table_split (fun r => entryRuns (entryKs B r)) hr
  have hlen : (2 * z :: 0 :: 0 :: tailAs B r).length = 4 * r + 3 := by
    simp only [List.length_cons, length_tailAs]
  have core := cycleCore (2 * z :: 0 :: 0 :: tailAs B r) (entryKs B r).1 (entryKs B r).2
    (2 * r + 1)
    (all_cons_of (isEven_two_mul z) (all_cons_of rfl (all_cons_of rfl (all_tailAs B r))))
    (by rw [hlen]; omega)
    (runs Dd Dl (replicate (3 - (entryKs B r).1.length) 0 ++ T) ++ [Dd, Cc]) R hR
  have hleft : runs Dd Dl (2 * z :: 0 :: 0 :: tailAs B r) ++
      (runs Dd Dl (((entryKs B r).1.map fun k => 4 * k + 2) ++ [4 * (entryKs B r).2]) ++
        (runs Dd Dl (replicate (3 - (entryKs B r).1.length) 0 ++ T) ++ [Dd, Cc])) =
      leftTape B z := by
    unfold leftTape tailAs
    rw [hT]
    simp only [entryRuns, runs_append, runs_cons, runs_nil, List.append_assoc, List.cons_append,
      List.nil_append]
  rw [hleft, hlen, show 4 * r + 3 + 1 = 2 * (2 * r + 2) by omega,
    replicate_append_leftTape] at core
  exact core

/-- On a word whose front run is the code of the halting symbol the machine
    halts. -/
theorem haltAt (z : Nat) (R : List (Fin 5)) (hR : R.all isBD = true) :
    Halts machine
      (.running u1 (Tape.atR (leftTape B z) (replicate (4 * (e * a) + 3) Bb ++ Dl :: R))) := by
  have core := haltCore (2 * z :: 0 :: 0 :: tailAs B (e * a)) R hR
  have hlen : (2 * z :: 0 :: 0 :: tailAs B (e * a)).length = 4 * (e * a) + 3 := by
    simp only [List.length_cons, length_tailAs]
  rw [hlen] at core
  exact core

/-- The cycle of `cycleAt` takes at least one step: the tape left of the head
    has grown. -/
theorem cycleAt_pos (z r : Nat) (hr : r < e * a) (R : List (Fin 5)) (hR : R.all isBD = true) :
    ∃ k, 0 < k ∧ iter (step machine) k
        (.running u1 (Tape.atR (leftTape B z) (replicate (4 * r + 3) Bb ++ Dl :: R))) =
      .running u1 (Tape.atR (leftTape B (2 * r + 2 + z))
        (R ++ Bb :: (runs Bb Dl (entryKs B r).1 ++ replicate (entryKs B r).2 Bb))) :=
  (cycleAt B z r hr R hR).iter_pos_of_ne (by
    intro heq
    have h := congrArg (fun c => match c with
      | Config.running _ t => t.left.length
      | Config.halted _ => 0) heq
    simp [Tape.atR, leftTape, runs_cons] at h
    omega)

/-- A data symbol at the front of the word is moved to its back. -/
theorem cycleData (z : Nat) (i : Fin a) (rest : List (BiTag.Sym (Fin a) (Fin e)))
    (he : 0 < e) :
    ∃ z' k, 0 < k ∧ iter (step machine) k (startCfg B z (.a i :: rest)) =
      startCfg B z' (rest ++ [.a i]) := by
  have core := cycleAt_pos B z i.val (NearyWoods.entry_data_lt he i.isLt) (encWord rest)
    (all_encWord rest)
  have hks : entryKs B i.val = dataKs i.val := NearyWoods.entry_data B dataKs (ctlKs a e) i
  rw [hks, print_data (e := e) i, ← encWord_append, ← encWord_data] at core
  exact ⟨_, core⟩

/-- A control symbol with productions at the front of the word is replaced,
    with the data symbol behind it, by their production at the back. -/
theorem cycleCtl (z : Nat) (j : Fin e) (f : Fin a → BiTag.Prod (Fin a) (Fin e))
    (hp : B.prod j = some f) (hj : j.val + 1 ≠ e) (i : Fin a)
    (rest : List (BiTag.Sym (Fin a) (Fin e))) :
    ∃ z' k, 0 < k ∧ iter (step machine) k (startCfg B z (.e j :: .a i :: rest)) =
      startCfg B z' (rest ++ (f i).word) := by
  have core := cycleAt_pos B z (a + j.val * a + i.val)
    (NearyWoods.entry_ctl_lt (by have := j.isLt; omega) i.isLt) (encWord rest) (all_encWord rest)
  have hks : entryKs B (a + j.val * a + i.val) = ctlKs a e (some (f i)) :=
    NearyWoods.entry_ctl B dataKs (ctlKs a e) hp i
  rw [hks, print_ctl, ← encWord_append, ← encWord_ctl j hj] at core
  exact ⟨_, core⟩

/-- On a word that starts with the halting symbol the machine halts. -/
theorem halting (z : Nat) (j : Fin e) (hj : j.val + 1 = e)
    (rest : List (BiTag.Sym (Fin a) (Fin e))) :
    Halts machine (startCfg B z (.e j :: rest)) := by
  have core := haltAt B z (encWord rest) (all_encWord rest)
  rw [← encWord_halt j hj] at core
  exact core

/-- The machine halts on the code of a bi-tag system in normal form exactly
    when the system halts. -/
theorem halts_iff (w : List (BiTag.Sym (Fin a) (Fin e))) (h : B.Normal w) :
    HaltsFrom machine u1 (encodeTape B w) ↔ B.Halts w := by
  refine NearyWoods.halts_iff_of_cycles machine B (startCfg B) (fun _ _ => True)
    (fun _ _ => rfl) ?_ ?_ ?_ (s := 0) h trivial
  · intro z i rest hn _
    obtain ⟨z', k, hk, hrun⟩ := cycleData B z i rest (by have := hn.two_le_ctl; omega)
    exact ⟨z', k, hk, trivial, hrun⟩
  · intro z j f i rest hn _ hp
    have hj : j.val + 1 ≠ e := fun he => by
      have hnone := (hn.halt_iff j).mpr he
      rw [hp] at hnone
      exact absurd hnone (by simp)
    obtain ⟨z', k, hk, hrun⟩ := cycleCtl B z j f hp hj i rest
    exact ⟨z', k, hk, trivial, hrun⟩
  · intro z j rest hn _ hp
    exact halting B z j ((hn.halt_iff j).mp hp) rest

end Encoding

/-! ## The witness -/

/-- The machine simulates every bi-tag system in normal form, from one start
    state. -/
def biTagWitness : UniformBiTagUTMWitness machine fun _ _ B w => B.Normal w where
  startState := u1
  encodeTape B w := encodeTape B w
  correct B w h := halts_iff B w h

/-- Neary and Woods's machine with 5 states and 5 symbols is a standard
    universal Turing machine, with one start state for every encoded input. -/
def uniformWitness : UniformUTMWitness machine := biTagWitness.toUniformOfNormal

/-- The same as a `StandardUTMWitness`. -/
def witness : StandardUTMWitness machine := uniformWitness.toStandard

/-! ## A run -/

namespace Example

open BiTag.Example (b1 w1)

/-- The tape for Example 2.1 of the paper, the system `b1` of
    `Utmost/BiTag.lean` on `a₁ e₀ a₀`, against the paper's Equation (4) and
    Tables 1 and 2 written out for `q = 2` and `h = 3`: `c d δ`, the four
    productions `P(e, a)` with a `δ` between them, the two productions `P(a)`
    each after `δ δ`, and `δ δ δ`; then the word `b⁷ δ b⁸ b³ δ` from the head
    on. -/
example : (encodeTape b1 w1).left.reverse.map (·.val) =
      [0, 4, 2] ++
        ([2, 2] ++ replicate 110 4 ++ [2] ++ replicate 26 4) ++ [2] ++
        ([2, 2] ++ replicate 32 4 ++ [2] ++ replicate 10 4) ++ [2] ++
        ([2, 2] ++ replicate 110 4 ++ [2] ++ replicate 26 4) ++ [2] ++
        ([2, 2] ++ replicate 32 4 ++ [2] ++ replicate 26 4) ++
        ([2, 2] ++ ([2, 2] ++ replicate 26 4)) ++ ([2, 2] ++ ([2, 2] ++ replicate 10 4)) ++
        [2, 2, 2] ∧
    ((encodeTape b1 w1).head :: (encodeTape b1 w1).right).map (·.val) =
      replicate 7 1 ++ [2] ++ replicate 8 1 ++ replicate 3 1 ++ [2] := by
  decide +kernel

/-- A small system in normal form: one data symbol, and `e₀ a₀ → a₀ e₁` with
    `e₁` halting. -/
def tiny : BiTag (Fin 1) (Fin 2) where
  prod j := match j.val with
    | 0 => some fun _ => .one 0 1
    | _ => none

/-- On `a₀ e₀ a₀` it halts after four steps, at `e₁ a₀ a₀`. -/
example : tiny.run 4 [.a 0, .e 0, .a 0] = [.e 1, .a 0, .a 0] ∧
    tiny.isHalted (tiny.run 3 [.a 0, .e 0, .a 0]) = false ∧
    tiny.isHalted (tiny.run 4 [.a 0, .e 0, .a 0]) = true := by
  decide +kernel

example : tiny.Normal [.a 0, .e 0, .a 0] where
  halt_iff := by decide +kernel
  two_le_ctl := by decide
  config := ⟨[0], 0, [0], rfl⟩
  three_le := by decide

/-- The machine halts on its tape after exactly 5118 steps, the count
    `src/universal/neary_woods.rs` has for the same system
    (`u5x5_steps_match_the_lean_example`). -/
example : (run machine 5117 (.running u1 (encodeTape tiny [.a 0, .e 0, .a 0]))).isHalted = false ∧
    (run machine 5118 (.running u1 (encodeTape tiny [.a 0, .e 0, .a 0]))).isHalted = true := by
  decide +kernel

end Example

end M5N5

end Utmost
