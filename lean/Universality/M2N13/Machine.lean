import Utmost.Sweep
import Universality.M2N14.Register

/-!
# The (2, 13) machine, phase by phase

The machine, its symbols, and what it does in each phase. The tape is

    P P p … p   p P p … P     > > … > [<] [<]     word     e or o
    left end    register      row                 bits     end mark

with blank tape on both sides. The register is the one of the (2, 14)
machine, `Universality/M2N14/Register.lean`, which has no machine in it and
is used here as it stands. Everything in this file is a `Reaches` between two
configurations; `Universality/M2N13.lean` puts them together.

The table is that of the (2, 14) machine (`Universality/M2N14/Machine.lean`)
with three changes, and the phases are the same phases. What differs:

- **One blank.** `q`, the cell that stands for a `P` still owed, is the
  blank. Inside the register nothing changes: an owed cell is a written `0`.
- **The left end** is not a fixed cell. It is `P P` with `t` cells `p` after
  it, and beyond it the tape is blank. A visit in state `A` inverts all of
  it, finds the blank, and comes back in state `B` with `P P` moved one cell
  out and `t + 1` cells `p` (`reflect`). So the left end grows by a cell at
  every visit, and `regL n t s` carries the count.
- **The right end** always has a mark: `e` behind a word at rest, `o` behind
  a word that is being extended. State `A` never reaches the blank there.
  State `B` does, once for every bit appended (`ext_B`), and writes the new
  `o` on it. State `B` on `e` is the halt.

## The register

The right half *asks* by entering the register from the right in state `A`.
`ask_false` and `ask_true` are the two answers for a register `regL n t s`
whose string `s` has length `2 ^ n`:

- head of `s` is `false`: the head comes back in state `B`, and the register
  is `regL n (t + 1)` of `s` rotated by one;
- head of `s` is `true`: the head comes back in state `A`, one cell early,
  with `q` in the last cell where the rotated register has `P`. The next ask
  (`ask_pending`) finds the `q`, writes the `P` and comes back in state `B`
  at once, without going to the left end.

## The word

The bits of the word are written in one of three alphabets: `i I` at rest,
`x X` while a grill is being appended, and `a A` in passing. The row left of
the word is `>`, with its last one or two cells `<` while the word is
*blocked*.

- `blocked_B`: a blocked word ignores an answer in state `B`;
- `blocked_A`: an answer in state `A` takes one `<` off;
- `deq0`: an unblocked `i I` word whose first bit is `0` loses it and is
  blocked twice;
- `deq1`: one whose first bit is `1` loses it and goes over to `x X`, and
  its `e` becomes `o`;
- `ext_B`: an `x X` word is inverted and a `1` is appended;
- `ext_A`: an `x X` word is inverted, goes back to `i I` and `e`, and is
  blocked once;
- `idle_halt`: on the empty word the machine halts.

`step0` and `step1` are one Grill Tag step each, from the moment the head
arrives in state `B` at an unblocked `i I` word to the next such moment: the
commands of one run, `2 m + 1` times `false`, `true`, `j` times `false`,
`true`, are read off the front of the register's string and end up at its
back, and the left end has grown by one cell for each of them.
-/

namespace Utmost

namespace M2N13

open List (replicate)
open M2N14 (pxorAux outAux enc enc_visit enc_ne_nil blk ext map_not_not map_not_iter_ext)

/-- Standard-format TM (2, 13): `cRBaLB3LA2RA6RA7RA8LA9LA7RA6RA1LAcLAbLA_1LA7RB2LA2RB2LB2RA4LB5LB7RB6RB---0RAbRB` -/
def machine : Utmost.TM 2 13 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨12, by omega⟩ .R ⟨1, by omega⟩
  | 0, 1 => .step ⟨10, by omega⟩ .L ⟨1, by omega⟩
  | 0, 2 => .step ⟨3, by omega⟩ .L ⟨0, by omega⟩
  | 0, 3 => .step ⟨2, by omega⟩ .R ⟨0, by omega⟩
  | 0, 4 => .step ⟨6, by omega⟩ .R ⟨0, by omega⟩
  | 0, 5 => .step ⟨7, by omega⟩ .R ⟨0, by omega⟩
  | 0, 6 => .step ⟨8, by omega⟩ .L ⟨0, by omega⟩
  | 0, 7 => .step ⟨9, by omega⟩ .L ⟨0, by omega⟩
  | 0, 8 => .step ⟨7, by omega⟩ .R ⟨0, by omega⟩
  | 0, 9 => .step ⟨6, by omega⟩ .R ⟨0, by omega⟩
  | 0, 10 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 11 => .step ⟨12, by omega⟩ .L ⟨0, by omega⟩
  | 0, 12 => .step ⟨11, by omega⟩ .L ⟨0, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨7, by omega⟩ .R ⟨1, by omega⟩
  | 1, 2 => .step ⟨2, by omega⟩ .L ⟨0, by omega⟩
  | 1, 3 => .step ⟨2, by omega⟩ .R ⟨1, by omega⟩
  | 1, 4 => .step ⟨2, by omega⟩ .L ⟨1, by omega⟩
  | 1, 5 => .step ⟨2, by omega⟩ .R ⟨0, by omega⟩
  | 1, 6 => .step ⟨4, by omega⟩ .L ⟨1, by omega⟩
  | 1, 7 => .step ⟨5, by omega⟩ .L ⟨1, by omega⟩
  | 1, 8 => .step ⟨7, by omega⟩ .R ⟨1, by omega⟩
  | 1, 9 => .step ⟨6, by omega⟩ .R ⟨1, by omega⟩
  | 1, 10 => .halt
  | 1, 11 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 1, 12 => .step ⟨11, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

/-! ## Symbols and states

`q o < > i I a A x X e p P`, in that order. -/

/-- `q`, the blank, and inside the register a `P` that is still owed. -/
abbrev Q : Fin 13 := 0
/-- `o`, the mark at the end of a word that is being extended. -/
abbrev O : Fin 13 := 1
/-- `<`, a cell of the row that blocks the word, or one the head has passed. -/
abbrev Lf : Fin 13 := 2
/-- `>`, a cell of the row at rest. -/
abbrev Rt : Fin 13 := 3
/-- `i`, a `0` of the word at rest. -/
abbrev Il : Fin 13 := 4
/-- `I`, a `1` of the word at rest. -/
abbrev Iu : Fin 13 := 5
/-- `a`, a `0` of the word in passing. -/
abbrev Al : Fin 13 := 6
/-- `A`, a `1` of the word in passing. -/
abbrev Au : Fin 13 := 7
/-- `x`, a `0` of a word that is being extended. -/
abbrev Xl : Fin 13 := 8
/-- `X`, a `1` of a word that is being extended. -/
abbrev Xu : Fin 13 := 9
/-- `e`, the mark at the end of a word at rest. -/
abbrev E : Fin 13 := 10
/-- `p`, a `0` of the register, and a cell of the left end. -/
abbrev Pl : Fin 13 := 11
/-- `P`, a `1` of the register, and the two outermost cells of the left end. -/
abbrev Pu : Fin 13 := 12

/-- The source's state `0`. -/
abbrev qA : Fin 2 := 0
/-- The source's state `1`. -/
abbrev qB : Fin 2 := 1

/-- A bit of the register. -/
def cP : Bool → Fin 13
  | true => Pu
  | false => Pl

/-- A bit of the word at rest. -/
def cI : Bool → Fin 13
  | true => Iu
  | false => Il

/-- A bit of the word in passing. -/
def cA : Bool → Fin 13
  | true => Au
  | false => Al

/-- A bit of a word that is being extended. -/
def cX : Bool → Fin 13
  | true => Xu
  | false => Xl

/-! ## What each state writes -/

theorem write_qA_Rt : machine.write qA Rt = Lf := rfl
theorem write_qA_Lf : machine.write qA Lf = Rt := rfl
theorem write_qB_Rt : machine.write qB Rt = Lf := rfl
theorem write_qA_Au : machine.write qA Au = Xu := rfl
theorem write_qA_Pl : machine.write qA Pl = Pu := rfl
theorem write_qA_Pu : machine.write qA Pu = Pl := rfl
theorem write_qB_Pu : machine.write qB Pu = Pl := rfl
theorem cX_true : cX true = Xu := rfl

theorem map_map_of {f g : Bool → Fin 13} {h : Fin 13 → Fin 13} (hfg : ∀ b, h (f b) = g b)
    (w : List Bool) : (w.map f).map h = w.map g := by
  rw [List.map_map]
  exact List.map_congr_left fun b _ => hfg b

theorem map_map_not_of {f g : Bool → Fin 13} {h : Fin 13 → Fin 13} (hfg : ∀ b, h (f b) = g (!b))
    (w : List Bool) : (w.map f).map h = (w.map (!·)).map g := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun b _ => hfg b

theorem map_wA_cI (w : List Bool) : (w.map cI).map (machine.write qA) = w.map cA :=
  map_map_of (fun b => by cases b <;> rfl) w

theorem map_wA_cA (w : List Bool) : (w.map cA).map (machine.write qA) = w.map cX :=
  map_map_of (fun b => by cases b <;> rfl) w

theorem map_wB_cA (w : List Bool) : (w.map cA).map (machine.write qB) = w.map cI :=
  map_map_of (fun b => by cases b <;> rfl) w

theorem map_wA_cX (w : List Bool) :
    (w.map cX).map (machine.write qA) = (w.map (!·)).map cA :=
  map_map_not_of (fun b => by cases b <;> rfl) w

theorem map_wB_cX (w : List Bool) :
    (w.map cX).map (machine.write qB) = (w.map (!·)).map cA :=
  map_map_not_of (fun b => by cases b <;> rfl) w

theorem map_wA_cP (w : List Bool) :
    (w.map cP).map (machine.write qA) = (w.map (!·)).map cP :=
  map_map_not_of (fun b => by cases b <;> rfl) w

/-- A coded word passes a test that both of its letters pass. -/
theorem all_map_bool {f : Bool → Fin 13} {p : Fin 13 → Bool} (h : ∀ b, p (f b) = true)
    (w : List Bool) : (w.map f).all p = true := by
  rw [List.all_map, List.all_eq_true]
  exact fun b _ => h b

/-- A step to the right from the blank cell past the left end of the written
    tape: the mirror of `Reaches.atR_nil_left`. -/
theorem atL_nil_right {m n : Nat} [NeZero n] (M : TM m n) {q q' : Fin m} {w : Fin n}
    (h : M.trans q (blank n) = .step w .R q') (R : List (Fin n)) :
    Reaches M (.running q (Tape.atL [] R)) (.running q' (Tape.atR [w] R)) :=
  Reaches.of_step (by
    cases R <;> simp [step, Tape.atR, Tape.atL, h, Tape.move, Tape.moveRight])

/-- The left end of the tape after `t` visits, nearest cell first: `t` cells
    `p` and two cells `P`, with blank tape beyond. -/
def bnd (t : Nat) : List (Fin 13) := replicate t Pl ++ [Pu, Pu]

/-- Bring every tape in the context to one normal form: appends nested to the
    right, reversals and maps pushed to the leaves, runs of a known length
    unfolded at the front, and the symbols a state writes computed. Extra
    rewrite rules go in the brackets. -/
local macro "tape_nf" "[" rules:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_reverse,
    List.reverse_replicate, List.map_append, List.map_cons, List.map_nil, List.map_reverse,
    List.map_replicate, List.replicate_succ, replicate_append_cons,
    write_qA_Rt, write_qA_Lf, write_qB_Rt, write_qA_Au, write_qA_Pl, write_qA_Pu, write_qB_Pu,
    cX_true, map_wA_cI, map_wA_cA, map_wB_cA, map_wA_cX, map_wB_cX, map_wA_cP, map_not_not,
    $rules,*] at *)

/-! ## The left end -/

/-- A visit to the left end. State `A` inverts it on the way out, `p` to `P`
    and the two `P` to `p`, and writes a new `P` on the blank beyond. State
    `B` then turns the first `p` into an owed `q`, state `A` inverts the
    second and pays the `q`, and state `B` runs back writing `p`. The two `P`
    are one cell further out, and there is one more `p`: `7 + 2 t` steps. -/
theorem reflect (t : Nat) (R : List (Fin 13)) :
    Reaches machine (.running qA (Tape.atL (bnd t) R))
      (.running qB (Tape.atR (bnd (t + 1)) R)) := by
  have h1 : (replicate t Pl ++ [Pu, Pu]).all (machine.loops .L qA) = true :=
    all_append_of (all_replicate_of (by decide) t) (by decide)
  have s1 := Reaches.sweepL machine qA (replicate t Pl ++ [Pu, Pu]) h1 [] R
  have s2 := atL_nil_right machine (q := qA) (w := Pu) (q' := qB) rfl
    (Pl :: Pl :: (replicate t Pu ++ R))
  have s3 := Reaches.atR_right machine (q := qB) (a := Pl) (w := Q) (q' := qA) rfl [Pu]
    (Pl :: (replicate t Pu ++ R))
  have s4 := Reaches.atR_left machine (q := qA) (a := Pl) (w := Pu) (q' := qA) rfl [Q, Pu]
    (replicate t Pu ++ R)
  have s5 := Reaches.atL_right machine (q := qA) (a := Q) (w := Pu) (q' := qB) rfl [Pu]
    (Pu :: (replicate t Pu ++ R))
  have s6 := Reaches.sweepR machine qB (replicate (t + 1) Pu) (all_replicate_of (by decide) _)
    [Pu, Pu] R
  tape_nf [bnd]
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))

/-! ## The register -/

/-- The outcome of a pass over the register that leaves the cells
    `x :: pxorAux x r` left of the head, in front of `L`: back in state `B`
    past the last cell if the carry out is `false`, and in state `A` with `q`
    in the last cell if it is `true`. -/
def RPass (R : List (Fin 13)) (r : List Bool) (x : Bool) (L : List (Fin 13))
    (start : Config 2 13) : Prop :=
  (outAux x r = false →
    Reaches machine start
      (.running qB (Tape.atR (((x :: pxorAux x r).map cP).reverse ++ L) R))) ∧
  (outAux x r = true → ∃ Y, ((x :: pxorAux x r).map cP).reverse = Pu :: Y ∧
    Reaches machine start (.running qA (Tape.atR (Q :: (Y ++ L)) R)))

/-- State `B` on `p` followed by another cell: the `p` becomes `q`, the next
    cell is inverted in state `A`, and the `q` becomes `P`. -/
theorem carry (b : Bool) (L T : List (Fin 13)) :
    Reaches machine (.running qB (Tape.atR L (Pl :: cP (!b) :: T)))
      (.running qB (Tape.atR (Pu :: L) (cP b :: T))) := by
  have s1 := Reaches.atR_right machine (q := qB) (a := Pl) (w := Q) (q' := qA) rfl L
    (cP (!b) :: T)
  have s2 := Reaches.atR_left machine (q := qA) (a := cP (!b)) (w := cP b) (q' := qA)
    (by cases b <;> rfl) (Q :: L) T
  have s3 := Reaches.atL_right machine (q := qA) (a := Q) (w := Pu) (q' := qB) rfl L (cP b :: T)
  exact s1.trans (s2.trans s3)

/-- One more cell in front of a pass. -/
theorem RPass.cons {R : List (Fin 13)} {r : List Bool} {x b x' : Bool} {L : List (Fin 13)}
    {start c₁ : Config 2 13} (hx : (x ^^ b) = x') (hstep : Reaches machine start c₁)
    (ih : RPass R r x' (cP x :: L) c₁) : RPass R (b :: r) x L start := by
  have e1 : outAux x (b :: r) = outAux x' r := by rw [← hx]; rfl
  have e2 : pxorAux x (b :: r) = x' :: pxorAux x' r := by rw [← hx]; rfl
  unfold RPass at ih ⊢
  rw [e1, e2]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hstep.trans (ih.1 h)
    simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append] using this
  · obtain ⟨Y, hY, hr⟩ := ih.2 h
    refine ⟨Y ++ [cP x], ?_, ?_⟩
    · rw [List.map_cons, List.reverse_cons, hY]
      rfl
    · have := hstep.trans hr
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using this

/-- The rightward pass. The cells have been inverted on the way left, and
    the first of them stands for the new bit `x`: state `B` writes `x` there
    and carries it into the next cell. -/
theorem rpass (R : List (Fin 13)) : ∀ (r : List Bool) (x : Bool) (L : List (Fin 13)),
    RPass R r x L (.running qB (Tape.atR L (cP (!x) :: ((r.map (!·)).map cP ++ R))))
  | [], false, L =>
    ⟨fun _ => Reaches.atR_right machine (q := qB) (a := Pu) (w := Pl) (q' := qB) rfl L R,
      fun h => absurd h (by decide)⟩
  | [], true, L =>
    ⟨fun h => absurd h (by decide),
      fun _ => ⟨[], rfl,
        Reaches.atR_right machine (q := qB) (a := Pl) (w := Q) (q' := qA) rfl L R⟩⟩
  | false :: r, false, L =>
    RPass.cons (x' := false) rfl
      (Reaches.atR_right machine (q := qB) (a := Pu) (w := Pl) (q' := qB) rfl L _)
      (rpass R r false (Pl :: L))
  | true :: r, false, L =>
    RPass.cons (x' := true) rfl
      (Reaches.atR_right machine (q := qB) (a := Pu) (w := Pl) (q' := qB) rfl L _)
      (rpass R r true (Pl :: L))
  | false :: r, true, L =>
    RPass.cons (x' := true) rfl (carry false L _) (rpass R r true (Pu :: L))
  | true :: r, true, L =>
    RPass.cons (x' := false) rfl (carry true L _) (rpass R r false (Pu :: L))

/-- A whole visit to a register `b :: r`: left in state `A` inverting every
    cell, round at the left end, which grows, and the rightward pass. -/
theorem ask_reg (b : Bool) (r : List Bool) (t : Nat) (R : List (Fin 13)) :
    RPass R r b (bnd (t + 1))
      (.running qA (Tape.atL (((b :: r).map cP).reverse ++ bnd t) R)) := by
  have s1 := Reaches.sweepL machine qA ((b :: r).map cP).reverse
    (all_reverse_of (all_map_bool (fun b => by cases b <;> rfl) _)) (bnd t) R
  have s2 := reflect t ((((b :: r).map cP).reverse).reverse.map (machine.write qA) ++ R)
  have e : (((b :: r).map cP).reverse).reverse.map (machine.write qA) ++ R =
      cP (!b) :: ((r.map (!·)).map cP ++ R) := by
    rw [List.reverse_reverse, map_wA_cP]
    rfl
  rw [e] at s1 s2
  have h := rpass R r b (bnd (t + 1))
  exact ⟨fun ho => s1.trans (s2.trans (h.1 ho)), fun ho => by
    obtain ⟨Y, hY, hr⟩ := h.2 ho
    exact ⟨Y, hY, s1.trans (s2.trans hr)⟩⟩

/-- The register for the string `s`, as the tape left of the row: nearest
    cell first, ending in the left end after `t` visits. -/
def regL (n t : Nat) (s : List Bool) : List (Fin 13) := ((enc n s).map cP).reverse ++ bnd t

/-- An ask that is answered in state `B`. -/
theorem ask_false (n t : Nat) (s : List Bool) (h : (false :: s).length = 2 ^ n)
    (R : List (Fin 13)) :
    Reaches machine (.running qA (Tape.atL (regL n t (false :: s)) R))
      (.running qB (Tape.atR (regL n (t + 1) (s ++ [false])) R)) := by
  cases hr : enc n (false :: s) with
  | nil => exact absurd hr (enc_ne_nil n _ h)
  | cons b r =>
    obtain ⟨e1, e2⟩ := enc_visit n false s h b r hr
    have := (ask_reg b r t R).1 e2
    rw [regL, regL, hr, ← e1]
    exact this

/-- An ask that is answered in state `A`: the head leaves one cell early,
    and the last cell holds `q` where the rotated register has `P`. -/
theorem ask_true (n t : Nat) (s : List Bool) (h : (true :: s).length = 2 ^ n)
    (R : List (Fin 13)) :
    ∃ Y, regL n (t + 1) (s ++ [true]) = Pu :: Y ∧
      Reaches machine (.running qA (Tape.atL (regL n t (true :: s)) R))
        (.running qA (Tape.atR (Q :: Y) R)) := by
  cases hr : enc n (true :: s) with
  | nil => exact absurd hr (enc_ne_nil n _ h)
  | cons b r =>
    obtain ⟨e1, e2⟩ := enc_visit n true s h b r hr
    obtain ⟨Y, hY, hreach⟩ := (ask_reg b r t R).2 e2
    refine ⟨Y ++ bnd (t + 1), ?_, ?_⟩
    · rw [regL, ← e1, hY]
      rfl
    · rw [regL, hr]
      exact hreach

/-- The ask after one answered in state `A`: the `q` becomes the `P` it
    stood for, and the head comes back in state `B`. The left end is not
    visited. -/
theorem ask_pending (Y R : List (Fin 13)) :
    Reaches machine (.running qA (Tape.atL (Q :: Y) R)) (.running qB (Tape.atR (Pu :: Y) R)) :=
  Reaches.atL_right machine (q := qA) (a := Q) (w := Pu) (q' := qB) rfl Y R

/-! ## The word -/

/-- A blocked word ignores an answer in state `B`. -/
theorem blocked_B (g : Nat) (X T : List (Fin 13)) :
    Reaches machine (.running qB (Tape.atR X (replicate g Rt ++ Lf :: T)))
      (.running qA (Tape.atL X (replicate g Rt ++ Lf :: T))) := by
  have s1 := Reaches.sweepR machine qB (replicate g Rt) (all_replicate_of (by decide) g) X
    (Lf :: T)
  have s2 := Reaches.atR_left machine (q := qB) (a := Lf) (w := Lf) (q' := qA) rfl
    (replicate g Lf ++ X) T
  have s3 := Reaches.sweepL machine qA (replicate g Lf) (all_replicate_of (by decide) g) X
    (Lf :: T)
  tape_nf []
  exact s1.trans (s2.trans s3)

/-- An answer in state `A` takes one `<` off a blocked word. -/
theorem blocked_A (g : Nat) (X T : List (Fin 13)) :
    Reaches machine (.running qA (Tape.atR X (replicate g Rt ++ Lf :: T)))
      (.running qA (Tape.atL X (replicate (g + 1) Rt ++ T))) := by
  have s1 := Reaches.sweepR machine qA (replicate g Rt) (all_replicate_of (by decide) g) X
    (Lf :: T)
  have s2 := Reaches.atR_left machine (q := qA) (a := Lf) (w := Rt) (q' := qA) rfl
    (replicate g Lf ++ X) T
  have s3 := Reaches.sweepL machine qA (replicate g Lf) (all_replicate_of (by decide) g) X
    (Rt :: T)
  tape_nf []
  exact s1.trans (s2.trans s3)

/-- Dequeue a `0`: the bit becomes a cell of the row, and the word is blocked
    twice. -/
theorem deq0 (g : Nat) (X T : List (Fin 13)) :
    Reaches machine (.running qB (Tape.atR X (replicate (g + 1) Rt ++ Il :: T)))
      (.running qA (Tape.atL X (replicate g Rt ++ Lf :: Lf :: T))) := by
  have s1 := Reaches.sweepR machine qB (replicate (g + 1) Rt) (all_replicate_of (by decide) _) X
    (Il :: T)
  have s2 := Reaches.atR_left machine (q := qB) (a := Il) (w := Lf) (q' := qB) rfl
    (replicate (g + 1) Lf ++ X) T
  have s3 := Reaches.atL_left machine (q := qB) (a := Lf) (w := Lf) (q' := qA) rfl
    (replicate g Lf ++ X) (Lf :: T)
  have s4 := Reaches.sweepL machine qA (replicate g Lf) (all_replicate_of (by decide) g) X
    (Lf :: Lf :: T)
  tape_nf []
  exact s1.trans (s2.trans (s3.trans s4))

/-- Dequeue a `1`: the bit becomes a cell of the row, the rest of the word
    goes over to `x X`, and the `e` at its end becomes `o`. -/
theorem deq1 (g : Nat) (w : List Bool) (X : List (Fin 13)) :
    Reaches machine (.running qB (Tape.atR X (replicate (g + 1) Rt ++ Iu :: (w.map cI ++ [E]))))
      (.running qA (Tape.atL X (replicate (g + 2) Rt ++ (w.map cX ++ [O])))) := by
  have s1 := Reaches.sweepR machine qB (replicate (g + 1) Rt) (all_replicate_of (by decide) _) X
    (Iu :: (w.map cI ++ [E]))
  have s2 := Reaches.atR_right machine (q := qB) (a := Iu) (w := Lf) (q' := qA) rfl
    (replicate (g + 1) Lf ++ X) (w.map cI ++ [E])
  have s3 := Reaches.sweepR machine qA (w.map cI) (all_map_bool (fun b => by cases b <;> rfl) w)
    (Lf :: (replicate (g + 1) Lf ++ X)) [E]
  have s4 := Reaches.atR_left machine (q := qA) (a := E) (w := O) (q' := qA) rfl
    ((w.map cA).reverse ++ Lf :: (replicate (g + 1) Lf ++ X)) []
  have h5 : ((w.map cA).reverse ++ replicate (g + 2) Lf).all (machine.loops .L qA) = true :=
    all_append_of (all_reverse_of (all_map_bool (fun b => by cases b <;> rfl) w))
      (all_replicate_of (by decide) _)
  have s5 := Reaches.sweepL machine qA ((w.map cA).reverse ++ replicate (g + 2) Lf) h5 X [O]
  tape_nf []
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

/-- "Invert and append a one" on a word that is being extended. State `B`
    turns the `o` into the new bit, steps onto the blank past the end of the
    tape and writes the next `o` there. -/
theorem ext_B (g : Nat) (w : List Bool) (X : List (Fin 13)) :
    Reaches machine (.running qB (Tape.atR X (replicate g Rt ++ (w.map cX ++ [O]))))
      (.running qA (Tape.atL X (replicate g Rt ++ ((ext w).map cX ++ [O])))) := by
  have h1 : (replicate g Rt ++ w.map cX).all (machine.loops .R qB) = true :=
    all_append_of (all_replicate_of (by decide) g)
      (all_map_bool (fun b => by cases b <;> rfl) w)
  have s1 := Reaches.sweepR machine qB (replicate g Rt ++ w.map cX) h1 X [O]
  have s2 := Reaches.atR_right machine (q := qB) (a := O) (w := Au) (q' := qB) rfl
    (((w.map (!·)).map cA).reverse ++ (replicate g Lf ++ X)) []
  have s3 := Reaches.atR_nil_left machine (q := qB) (w := O) (q' := qA) rfl
    (Au :: (((w.map (!·)).map cA).reverse ++ (replicate g Lf ++ X)))
  have h4 : (Au :: (((w.map (!·)).map cA).reverse ++ replicate g Lf)).all
      (machine.loops .L qA) = true :=
    all_cons_of (by decide) (all_append_of
      (all_reverse_of (all_map_bool (fun b => by cases b <;> rfl) _))
      (all_replicate_of (by decide) g))
  have s4 := Reaches.sweepL machine qA
    (Au :: (((w.map (!·)).map cA).reverse ++ replicate g Lf)) h4 X [O]
  tape_nf [ext]
  exact s1.trans (s2.trans (s3.trans s4))

/-- "Invert and stop" on a word that is being extended: it goes back to
    `i I`, blocked once, and the `o` at its end becomes `e`. -/
theorem ext_A (g : Nat) (w : List Bool) (X : List (Fin 13)) :
    Reaches machine (.running qA (Tape.atR X (replicate (g + 1) Rt ++ (w.map cX ++ [O]))))
      (.running qA (Tape.atL X (replicate g Rt ++ Lf :: ((w.map (!·)).map cI ++ [E])))) := by
  have h1 : (replicate (g + 1) Rt ++ w.map cX).all (machine.loops .R qA) = true :=
    all_append_of (all_replicate_of (by decide) _)
      (all_map_bool (fun b => by cases b <;> rfl) w)
  have s1 := Reaches.sweepR machine qA (replicate (g + 1) Rt ++ w.map cX) h1 X [O]
  have s2 := Reaches.atR_left machine (q := qA) (a := O) (w := E) (q' := qB) rfl
    (((w.map (!·)).map cA).reverse ++ (replicate (g + 1) Lf ++ X)) []
  have s3 := Reaches.sweepL machine qB ((w.map (!·)).map cA).reverse
    (all_reverse_of (all_map_bool (fun b => by cases b <;> rfl) _))
    (replicate (g + 1) Lf ++ X) [E]
  have s4 := Reaches.atL_left machine (q := qB) (a := Lf) (w := Lf) (q' := qA) rfl
    (replicate g Lf ++ X) ((w.map (!·)).map cI ++ [E])
  have s5 := Reaches.sweepL machine qA (replicate g Lf) (all_replicate_of (by decide) g) X
    (Lf :: ((w.map (!·)).map cI ++ [E]))
  tape_nf []
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

/-- On the empty word the machine halts: state `B` runs along the row and
    finds the `e`. -/
theorem idle_halt (g : Nat) (X : List (Fin 13)) :
    Halts machine (.running qB (Tape.atR X (replicate g Rt ++ [E]))) := by
  have s1 := Reaches.sweepR machine qB (replicate g Rt) (all_replicate_of (by decide) g) X [E]
  exact (s1.trans (Reaches.of_step rfl)).halts rfl

/-! ## Runs of answers -/

/-- A blocked word lets `k` answers in state `B` go by. -/
theorem ignore_loop (n g : Nat) (T : List (Fin 13)) : ∀ (k t : Nat) (s : List Bool),
    (replicate k false ++ s).length = 2 ^ n →
    Reaches machine
      (.running qA (Tape.atL (regL n t (replicate k false ++ s)) (replicate g Rt ++ Lf :: T)))
      (.running qA (Tape.atL (regL n (t + k) (s ++ replicate k false))
        (replicate g Rt ++ Lf :: T)))
  | 0, t, s, _ => by
    rw [List.replicate_zero, List.nil_append, List.append_nil]
    exact Reaches.refl _ _
  | k + 1, t, s, h => by
    have e1 : replicate (k + 1) false ++ s = false :: (replicate k false ++ s) := by
      rw [List.replicate_succ, List.cons_append]
    have e2 : replicate k false ++ s ++ [false] = replicate k false ++ (s ++ [false]) :=
      List.append_assoc _ _ _
    have e3 : s ++ replicate (k + 1) false = (s ++ [false]) ++ replicate k false := by
      rw [List.replicate_succ, List.append_assoc]
      rfl
    have e4 : t + (k + 1) = t + 1 + k := by omega
    rw [e1] at h ⊢
    have s1 := ask_false n t _ h (replicate g Rt ++ Lf :: T)
    have s2 := blocked_B g (regL n (t + 1) (replicate k false ++ s ++ [false])) T
    rw [e2] at s1 s2
    have h' : (replicate k false ++ (s ++ [false])).length = 2 ^ n := by
      simp only [List.length_append, List.length_cons, List.length_replicate,
        List.length_nil] at h ⊢
      omega
    have s3 := ignore_loop n g T k (t + 1) (s ++ [false]) h'
    rw [e3, e4]
    exact s1.trans (s2.trans s3)

/-- A word that is being extended takes `k` answers in state `B`. -/
theorem extend_loop (n g : Nat) : ∀ (k t : Nat) (s w : List Bool),
    (replicate k false ++ s).length = 2 ^ n →
    Reaches machine
      (.running qA (Tape.atL (regL n t (replicate k false ++ s))
        (replicate g Rt ++ (w.map cX ++ [O]))))
      (.running qA (Tape.atL (regL n (t + k) (s ++ replicate k false))
        (replicate g Rt ++ ((iter ext k w).map cX ++ [O]))))
  | 0, t, s, w, _ => by
    rw [List.replicate_zero, List.nil_append, List.append_nil]
    exact Reaches.refl _ _
  | k + 1, t, s, w, h => by
    have e1 : replicate (k + 1) false ++ s = false :: (replicate k false ++ s) := by
      rw [List.replicate_succ, List.cons_append]
    have e2 : replicate k false ++ s ++ [false] = replicate k false ++ (s ++ [false]) :=
      List.append_assoc _ _ _
    have e3 : s ++ replicate (k + 1) false = (s ++ [false]) ++ replicate k false := by
      rw [List.replicate_succ, List.append_assoc]
      rfl
    have e4 : t + (k + 1) = t + 1 + k := by omega
    rw [e1] at h ⊢
    have s1 := ask_false n t _ h (replicate g Rt ++ (w.map cX ++ [O]))
    have s2 := ext_B g w (regL n (t + 1) (replicate k false ++ s ++ [false]))
    rw [e2] at s1 s2
    have h' : (replicate k false ++ (s ++ [false])).length = 2 ^ n := by
      simp only [List.length_append, List.length_cons, List.length_replicate,
        List.length_nil] at h ⊢
      omega
    have s3 := extend_loop n g k (t + 1) (s ++ [false]) (ext w) h'
    rw [e3, e4]
    exact s1.trans (s2.trans s3)

/-- The second half of a run. The word is blocked once and the register
    still owes a `P`. The owed answer and `j` more in state `B` are ignored,
    the next in state `A` unblocks the word, and the answer it owes arrives in
    state `B` at a word at rest. -/
theorem tail (n g j t : Nat) (s : List Bool) (Y T : List (Fin 13))
    (h : (replicate j false ++ true :: s).length = 2 ^ n)
    (hY : regL n t (replicate j false ++ true :: s) = Pu :: Y) :
    Reaches machine (.running qA (Tape.atL (Q :: Y) (replicate g Rt ++ Lf :: T)))
      (.running qB (Tape.atR (regL n (t + j + 1) (s ++ (replicate j false ++ [true])))
        (replicate (g + 1) Rt ++ T))) := by
  have s1 := ask_pending Y (replicate g Rt ++ Lf :: T)
  rw [← hY] at s1
  have s2 := blocked_B g (regL n t (replicate j false ++ true :: s)) T
  have s3 := ignore_loop n g T j t (true :: s) h
  have h' : (true :: (s ++ replicate j false)).length = 2 ^ n := by
    simp only [List.length_append, List.length_cons, List.length_replicate] at h ⊢
    omega
  obtain ⟨Y', hY', s4⟩ := ask_true n (t + j) (s ++ replicate j false) h'
    (replicate g Rt ++ Lf :: T)
  have s5 := blocked_A g (Q :: Y') T
  have s6 := ask_pending Y' (replicate (g + 1) Rt ++ T)
  rw [← hY', List.append_assoc] at s6
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))

/-! ## One Grill Tag step -/

theorem blk_append (m j : Nat) (s : List Bool) :
    blk (m, j) ++ s = replicate (2 * m + 1) false ++ true :: (replicate j false ++ true :: s) := by
  simp [blk]

theorem append_blk (m j : Nat) (s : List Bool) :
    s ++ blk (m, j) =
      (s ++ (replicate (2 * m + 1) false ++ [true])) ++ (replicate j false ++ [true]) := by
  simp [blk]

/-- A step on a word that starts with `0`: the bit is dequeued, and all the
    commands of the run are ignored. -/
theorem step0 (n g m j t : Nat) (s : List Bool) (T : List (Fin 13))
    (h : (blk (m, j) ++ s).length = 2 ^ n) :
    Reaches machine
      (.running qB (Tape.atR (regL n t (blk (m, j) ++ s)) (replicate (g + 1) Rt ++ Il :: T)))
      (.running qB (Tape.atR (regL n (t + (2 * m + j + 3)) (s ++ blk (m, j)))
        (replicate (g + 2) Rt ++ T))) := by
  rw [blk_append] at h ⊢
  rw [append_blk]
  have s1 := deq0 g (regL n t (replicate (2 * m + 1) false ++
    true :: (replicate j false ++ true :: s))) T
  have s2 := ignore_loop n g (Lf :: T) (2 * m + 1) t (true :: (replicate j false ++ true :: s)) h
  have h' : (true :: ((replicate j false ++ true :: s) ++ replicate (2 * m + 1) false)).length =
      2 ^ n := by
    simp only [List.length_append, List.length_cons, List.length_replicate] at h ⊢
    omega
  obtain ⟨Y, hY, s3⟩ := ask_true n (t + (2 * m + 1)) _ h' (replicate g Rt ++ Lf :: Lf :: T)
  have s4 := blocked_A g (Q :: Y) (Lf :: T)
  have e : (replicate j false ++ true :: s) ++ replicate (2 * m + 1) false ++ [true] =
      replicate j false ++ true :: (s ++ (replicate (2 * m + 1) false ++ [true])) := by
    simp only [List.append_assoc, List.cons_append]
  rw [e] at hY
  have h'' : (replicate j false ++ true :: (s ++ (replicate (2 * m + 1) false ++ [true]))).length =
      2 ^ n := by
    simp only [List.length_append, List.length_cons, List.length_replicate,
      List.length_nil] at h ⊢
    omega
  have s5 := tail n (g + 1) j (t + (2 * m + 1) + 1) _ Y T h'' hY
  have e5 : t + (2 * m + 1) + 1 + j + 1 = t + (2 * m + j + 3) := by omega
  rw [e5] at s5
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

/-- A step on a word that starts with `1`: the bit is dequeued and the grill
    of the run is appended. -/
theorem step1 (n g m j t : Nat) (s w : List Bool)
    (h : (blk (m, j) ++ s).length = 2 ^ n) :
    Reaches machine
      (.running qB (Tape.atR (regL n t (blk (m, j) ++ s))
        (replicate (g + 1) Rt ++ Iu :: (w.map cI ++ [E]))))
      (.running qB (Tape.atR (regL n (t + (2 * m + j + 3)) (s ++ blk (m, j)))
        (replicate (g + 2) Rt ++ ((w ++ grill m).map cI ++ [E])))) := by
  rw [blk_append] at h ⊢
  rw [append_blk]
  have s1 := deq1 g w (regL n t (replicate (2 * m + 1) false ++
    true :: (replicate j false ++ true :: s)))
  have s2 := extend_loop n (g + 2) (2 * m + 1) t (true :: (replicate j false ++ true :: s)) w h
  have h' : (true :: ((replicate j false ++ true :: s) ++ replicate (2 * m + 1) false)).length =
      2 ^ n := by
    simp only [List.length_append, List.length_cons, List.length_replicate] at h ⊢
    omega
  obtain ⟨Y, hY, s3⟩ := ask_true n (t + (2 * m + 1)) _ h'
    (replicate (g + 2) Rt ++ ((iter ext (2 * m + 1) w).map cX ++ [O]))
  have s4 := ext_A (g + 1) (iter ext (2 * m + 1) w) (Q :: Y)
  rw [map_not_iter_ext] at s4
  have e : (replicate j false ++ true :: s) ++ replicate (2 * m + 1) false ++ [true] =
      replicate j false ++ true :: (s ++ (replicate (2 * m + 1) false ++ [true])) := by
    simp only [List.append_assoc, List.cons_append]
  rw [e] at hY
  have h'' : (replicate j false ++ true :: (s ++ (replicate (2 * m + 1) false ++ [true]))).length =
      2 ^ n := by
    simp only [List.length_append, List.length_cons, List.length_replicate,
      List.length_nil] at h ⊢
    omega
  have s5 := tail n (g + 1) j (t + (2 * m + 1) + 1) _ Y ((w ++ grill m).map cI ++ [E]) h'' hY
  have e5 : t + (2 * m + 1) + 1 + j + 1 = t + (2 * m + j + 3) := by omega
  rw [e5] at s5
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

/-- A step moves the head at least once: the row is longer afterwards. -/
theorem idle_ne (L L' : List (Fin 13)) (g : Nat) (b : Bool) (T T' : List (Fin 13)) :
    (Config.running qB (Tape.atR L (replicate (g + 1) Rt ++ cI b :: T)) : Config 2 13) ≠
      .running qB (Tape.atR L' (replicate (g + 2) Rt ++ T')) := by
  intro h
  have ht : replicate g Rt ++ cI b :: T = replicate g Rt ++ Rt :: T' := by
    rw [replicate_append_cons g Rt T']
    simp only [List.replicate_succ, List.cons_append, Tape.atR, List.headD_cons,
      List.tail_cons] at h
    injection h with _ h
    injection h with _ _ h
  have hb := (List.cons.inj (List.append_cancel_left ht)).1
  cases b <;> exact absurd hb (by decide)

end M2N13

end Utmost
