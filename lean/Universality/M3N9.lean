import Utmost.Sweep
import Utmost.TagUniversality

/-!
# A universal Turing machine with 3 states and 9 symbols

The machine of M. Kudlek and Yu. Rogozhin, *A universal Turing machine with 3
states and 9 symbols* (DLT 2001, LNCS 2295, pp. 311–318, 2002), with its table
taken from p. 314. It simulates 2-tag systems. This file proves that it is a
standard universal Turing machine in the sense of `Utmost/Universality.lean`:
`uniformWitness : UniformUTMWitness machine`, with the blank tape symbol `0`,
a finite tape, one start state, and halting by the machine's one halting
entry.

## Symbols

The paper's nine symbols, in the order used here, are `1` with a left arrow
(the blank, `IL`), `1` (`I`), `1` with a right arrow (`IR`), `b`, `b` with a
left arrow, `b` with a right arrow (`B`, `BL`, `BR`), and `c`, `c` with a left
arrow, `c` with a right arrow (`C`, `CL`, `CR`). The states `q1`, `q2`, `q3`
are `A`, `B`, `C` of the machine string.

## The code

Let the system have symbols `0, …, n`, of which `n` is the halting symbol, and
let `mᵢ` be the length of the production of `i`. Symbol `i` has a unary code
of length `Nᵢ`, where `N₀ = 1` and `Nᵢ₊₁ = Nᵢ + 2 mᵢ + 2` (`codeLen`). The
tape is, left to right,

    1→ b   Pₙ₋₁ … P₁ P₀   b   1ᶻ   c 1^N(w₁) c 1^N(w₂) … c 1^N(wₗ) c→

with the head on the first `c`, in state `q3`. The production `x₁ … xₘ` of a
symbol is coded as `b 1 b  b b 1^N(xₘ)  …  b b 1^N(x₁)`. `leftTape` is
everything left of the head, written from the head outwards, and `encWord` is
the word. A fresh tape has `z = 0`; later the `1ᶻ` are the cells of the
symbols already read. This is the paper's code with the symbols numbered from
`0` and with the closing `c→` made explicit.

The number of `b`s between the head and the code of the production of `i` is
exactly `Nᵢ`, and between the head and the pair `1→ b` it is `Nₙ`. That is the
whole trick: the first symbol's code is used as a counter to find its
production.

## One cycle

A cycle starts in `q3` on the `c` that opens the word `y y' rest`, and has
three stages.

1. **Count** (`zigzag`, `stage1`). The opening `c` becomes `1`. Then, for each
   `1` in the code of `y`, the head goes left to the next unmarked `b`, marks
   it, and returns. Going right it puts left arrows on everything it crosses
   and going left it takes them off again, so the cells between the last
   marked `b` and the head are the *marked zone* `F`, all `1←` and `b←`. The
   invariant is `Tape.atR (F ++ blocks as ++ Rest) (1^|as| ++ R)` in `q1`,
   where `blocks as` are the runs of `1` closed by `b` still to be counted.
2. **Copy** (`toCopy`, `copy1`, `copyC`, `block`, `prodCopy`). When the count
   meets the `c` that closes the code of `y`, the head is at the code of the
   production of `y`. That `c` becomes a `1`, which is how `y'` is deleted:
   its code joins the run of `1`s. The loop invariant is `Tape.atL Rest Mid`
   in `q2`, with `Rest` the unread part of the production code and `Mid`
   everything to the right. For each `1` read the head runs to the right end,
   writes `1→` and comes back (`copy1`); the passes flip the arrows of `Mid`
   to the left and back to the right. On `b b` it writes `c→` at the right
   end instead (`copyC`), and that pass takes the arrows off `1` and `c`, so
   after each symbol the word is plain again.
3. **Restore** (`finish`). At the header `b 1 b` the head turns right in `q3`
   and takes the arrows off the `b`s up to the first `c`, which opens the
   third symbol of the old word. The production code is as it was and the
   tape is the code of `rest ++ p`, with `z` larger by `N(y) + N(y') + 2`.

On the code of the halting symbol the count runs through every production,
the copying loop finds `b` and then `1→`, and `(q3, 1→)` is the halting entry
(`haltEnd`). `cycleCore` and `haltCore` put the stages together for lists of
numbers; `cycle` and `halting` instantiate them for a tag system.

## What the proof needs from the system

`TwoTag.Normal`: the last symbol is the only halting symbol, no production is
empty, and no word on the run is shorter than two symbols. The third is
needed: on a word of one symbol the count finds no closing `c` and the machine
does not halt, although the tag system has. The Cocke–Minsky translation of
`Utmost/CockeMinsky.lean` produces systems in this form, which gives the
witness.
-/

namespace Utmost

namespace M3N9

open List (replicate)

/-- Standard-format TM (3, 9): `8LA8LA7RA4RA3LA4RA2LB1LC0RA_2LB0RB0RB5LC5LB4RB7RB8LB7RB_6LC1RC---8RA5LC3RC1RA1LC5LB` -/
def machine : Utmost.TM 3 9 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨8, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨8, by omega⟩ .L ⟨0, by omega⟩
  | 0, 2 => .step ⟨7, by omega⟩ .R ⟨0, by omega⟩
  | 0, 3 => .step ⟨4, by omega⟩ .R ⟨0, by omega⟩
  | 0, 4 => .step ⟨3, by omega⟩ .L ⟨0, by omega⟩
  | 0, 5 => .step ⟨4, by omega⟩ .R ⟨0, by omega⟩
  | 0, 6 => .step ⟨2, by omega⟩ .L ⟨1, by omega⟩
  | 0, 7 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 0, 8 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 1, 0 => .step ⟨2, by omega⟩ .L ⟨1, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 1, 2 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 1, 3 => .step ⟨5, by omega⟩ .L ⟨2, by omega⟩
  | 1, 4 => .step ⟨5, by omega⟩ .L ⟨1, by omega⟩
  | 1, 5 => .step ⟨4, by omega⟩ .R ⟨1, by omega⟩
  | 1, 6 => .step ⟨7, by omega⟩ .R ⟨1, by omega⟩
  | 1, 7 => .step ⟨8, by omega⟩ .L ⟨1, by omega⟩
  | 1, 8 => .step ⟨7, by omega⟩ .R ⟨1, by omega⟩
  | 2, 0 => .step ⟨6, by omega⟩ .L ⟨2, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 2 => .halt
  | 2, 3 => .step ⟨8, by omega⟩ .R ⟨0, by omega⟩
  | 2, 4 => .step ⟨5, by omega⟩ .L ⟨2, by omega⟩
  | 2, 5 => .step ⟨3, by omega⟩ .R ⟨2, by omega⟩
  | 2, 6 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 2, 7 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 2, 8 => .step ⟨5, by omega⟩ .L ⟨1, by omega⟩
  | _, _ => .halt

/-! ## Symbols and states -/

/-- `1` with a left arrow, the blank. -/
abbrev IL : Fin 9 := 0
/-- `1`. -/
abbrev I : Fin 9 := 1
/-- `1` with a right arrow. -/
abbrev IR : Fin 9 := 2
/-- `b`. -/
abbrev B : Fin 9 := 3
/-- `b` with a left arrow. -/
abbrev BL : Fin 9 := 4
/-- `b` with a right arrow. -/
abbrev BR : Fin 9 := 5
/-- `c`. -/
abbrev C : Fin 9 := 6
/-- `c` with a left arrow. -/
abbrev CL : Fin 9 := 7
/-- `c` with a right arrow. -/
abbrev CR : Fin 9 := 8

abbrev q1 : Fin 3 := 0
abbrev q2 : Fin 3 := 1
abbrev q3 : Fin 3 := 2

/-- `1` or `b`: the symbols of the production code at rest. -/
def isIB (a : Fin 9) : Bool := a == I || a == B

/-- `1` or `b` with a left arrow: the production code as stage one leaves it. -/
def isLB (a : Fin 9) : Bool := a == IL || a == BL

/-- The symbols state `q2` crosses on its way right. -/
def ok2 (a : Fin 9) : Bool := a == I || a == IR || a == BR || a == C || a == CR

/-- A symbol with a right arrow. -/
def isArr (a : Fin 9) : Bool := a == IR || a == BR || a == CR

/-- `1` or `b` with a right arrow: what stage three restores. -/
def isIBR (a : Fin 9) : Bool := a == I || a == BR

/-- Left arrows on `1` and `b`. -/
def toL (a : Fin 9) : Fin 9 := if a = I then IL else if a = B then BL else a

/-- Right arrows on `1` and `c`. -/
def arr (a : Fin 9) : Fin 9 := if a = I then IR else if a = C then CR else a

/-- Arrows off `1` and `c`. -/
def plp (a : Fin 9) : Fin 9 := if a = IR then I else if a = CR then C else a

/-- A right arrow on `b`. -/
def plR (a : Fin 9) : Fin 9 := if a = B then BR else a


/-! ## What each state writes -/

theorem write_q1_IL : machine.write q1 IL = CR := rfl
theorem write_q1_I : machine.write q1 I = CR := rfl
theorem write_q1_IR : machine.write q1 IR = CL := rfl
theorem write_q1_B : machine.write q1 B = BL := rfl
theorem write_q1_BL : machine.write q1 BL = B := rfl
theorem write_q1_BR : machine.write q1 BR = BL := rfl
theorem write_q1_C : machine.write q1 C = IR := rfl
theorem write_q1_CL : machine.write q1 CL = I := rfl
theorem write_q1_CR : machine.write q1 CR = IL := rfl
theorem write_q2_IL : machine.write q2 IL = IR := rfl
theorem write_q2_I : machine.write q2 I = IL := rfl
theorem write_q2_IR : machine.write q2 IR = IL := rfl
theorem write_q2_B : machine.write q2 B = BR := rfl
theorem write_q2_BL : machine.write q2 BL = BR := rfl
theorem write_q2_BR : machine.write q2 BR = BL := rfl
theorem write_q2_C : machine.write q2 C = CL := rfl
theorem write_q2_CL : machine.write q2 CL = CR := rfl
theorem write_q2_CR : machine.write q2 CR = CL := rfl
theorem write_q3_IL : machine.write q3 IL = C := rfl
theorem write_q3_I : machine.write q3 I = I := rfl
theorem write_q3_IR : machine.write q3 IR = IR := rfl
theorem write_q3_B : machine.write q3 B = CR := rfl
theorem write_q3_BL : machine.write q3 BL = BR := rfl
theorem write_q3_BR : machine.write q3 BR = B := rfl
theorem write_q3_C : machine.write q3 C = I := rfl
theorem write_q3_CL : machine.write q3 CL = I := rfl
theorem write_q3_CR : machine.write q3 CR = BR := rfl

theorem toL_I : toL I = IL := rfl
theorem toL_B : toL B = BL := rfl
theorem arr_IR : arr IR = IR := rfl
theorem plp_I : plp I = I := rfl
theorem plp_IR : plp IR = I := rfl
theorem plp_BR : plp BR = BR := rfl
theorem plp_C : plp C = C := rfl
theorem plp_CR : plp CR = C := rfl
theorem plR_I : plR I = I := rfl
theorem plR_B : plR B = BR := rfl

theorem map_plp_plp (l : List (Fin 9)) : (l.map plp).map plp = l.map plp := by
  rw [List.map_map]
  exact List.map_congr_left fun a _ => (by decide : ∀ a : Fin 9, (plp ∘ plp) a = plp a) a

/-- Bring every tape in the context to one normal form: appends nested to the
    right, reversals and maps pushed to the leaves, and the symbols a state
    writes computed. Extra rewrite rules go in the brackets. -/
local macro "tape_nf" "[" rules:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_reverse,
    List.reverse_replicate, List.map_append, List.map_cons, List.map_nil, List.map_reverse,
    List.map_replicate, replicate_append_cons, map_plp_plp,
    write_q1_IL, write_q1_I, write_q1_IR, write_q1_B, write_q1_BL, write_q1_BR, write_q1_C,
    write_q1_CL, write_q1_CR, write_q2_IL, write_q2_I, write_q2_IR, write_q2_B, write_q2_BL,
    write_q2_BR, write_q2_C, write_q2_CL, write_q2_CR, write_q3_IL, write_q3_I, write_q3_IR,
    write_q3_B, write_q3_BL, write_q3_BR, write_q3_C, write_q3_CL, write_q3_CR,
    toL_I, toL_B, arr_IR, plp_I, plp_IR, plp_BR, plp_C, plp_CR, plR_I, plR_B, $rules,*] at *)

/-! ## Stage one: counting off the code of the first symbol -/

/-- One count. The head takes a `1` from the word, crosses the marked zone `F`
    and the `1`s beyond it to the next `b`, marks it, and comes back. -/
theorem zigzag (F : List (Fin 9)) (hF : F.all isLB = true) (a : Nat) (Rest R : List (Fin 9)) :
    Reaches machine (.running q1 (Tape.atR (F ++ replicate a I ++ B :: Rest) (I :: R)))
      (.running q1 (Tape.atR (IL :: F ++ replicate a IL ++ BL :: Rest) R)) := by
  have hxs : (F ++ replicate a I).all (machine.loops .L q1) = true :=
    all_append_of (all_imp hF (by decide)) (all_replicate_of (by decide) a)
  have hys : ((F ++ replicate a I).reverse.map (machine.write q1) ++ [CR]).all
      (machine.loops .R q1) = true :=
    all_append_of (all_map_of (all_reverse_of
      (all_append_of (all_imp hF (q := fun a => isLB a || a == I) (by decide))
        (all_replicate_of (by decide) a))) (by decide)) (by decide)
  have s1 := Reaches.atR_left machine (q := q1) (a := I) (w := CR) (q' := q1) rfl
    (F ++ replicate a I ++ B :: Rest) R
  have s2 := Reaches.sweepL machine q1 (F ++ replicate a I) hxs (B :: Rest) (CR :: R)
  have s3 := Reaches.atL_right machine (q := q1) (a := B) (w := BL) (q' := q1) rfl Rest
    ((F ++ replicate a I).reverse.map (machine.write q1) ++ CR :: R)
  have s4 := Reaches.sweepR machine q1 ((F ++ replicate a I).reverse.map (machine.write q1) ++ [CR])
    hys (BL :: Rest) R
  have e : ((F ++ replicate a I).reverse.map (machine.write q1) ++ [CR]).reverse.map
      (machine.write q1) ++ BL :: Rest = IL :: F ++ replicate a IL ++ BL :: Rest := by
    have hF' : (F.map (machine.write q1)).map (machine.write q1) = F := by
      rw [List.map_map]
      exact map_eq_self_of_all hF (by decide)
    simp only [List.reverse_append, List.map_append, List.map_reverse, List.reverse_reverse,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
      List.map_replicate, List.reverse_replicate, List.append_assoc, List.cons_append, hF']
    rfl
  rw [e] at s4
  simp only [List.append_assoc, List.cons_append, List.nil_append] at *
  exact s1.trans (s2.trans (s3.trans s4))

/-- The blocks of the production code as stage one sees them: each number is
    a run of `1`s closed by a `b`. -/
def blocks (as : List Nat) : List (Fin 9) := as.flatMap fun a => replicate a I ++ [B]

theorem blocks_cons (a : Nat) (as : List Nat) :
    blocks (a :: as) = replicate a I ++ B :: blocks as := by
  simp [blocks]

theorem blocks_append (as bs : List Nat) : blocks (as ++ bs) = blocks as ++ blocks bs := by
  simp [blocks]

theorem all_blocks (as : List Nat) : (blocks as).all isIB = true := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [blocks_cons]
    exact all_append_of (all_replicate_of (by decide) a) (all_cons_of (by decide) ih)

/-- Stage one. One `1` of the word is spent for each block passed. -/
theorem stage1 (as : List Nat) (F : List (Fin 9)) (hF : F.all isLB = true)
    (Rest R : List (Fin 9)) :
    Reaches machine (.running q1 (Tape.atR (F ++ blocks as ++ Rest) (replicate as.length I ++ R)))
      (.running q1 (Tape.atR (replicate as.length IL ++ F ++ (blocks as).map toL ++ Rest) R)) := by
  induction as generalizing F with
  | nil => exact Reaches.refl _ _
  | cons a as ih =>
    have s1 := zigzag F hF a (blocks as ++ Rest) (replicate as.length I ++ R)
    have hF' : (IL :: F ++ replicate a IL ++ [BL]).all isLB = true :=
      all_append_of (all_append_of (all_cons_of (by decide) hF) (all_replicate_of (by decide) a))
        (by decide)
    have s2 := ih (IL :: F ++ replicate a IL ++ [BL]) hF'
    have e : replicate as.length IL ++ (IL :: F ++ replicate a IL ++ [BL]) ++
        (blocks as).map toL ++ Rest =
        replicate (a :: as).length IL ++ F ++ (blocks (a :: as)).map toL ++ Rest := by
      simp only [blocks_cons, List.length_cons, List.replicate_succ', List.map_append,
        List.map_cons, List.map_replicate, List.append_assoc, List.cons_append, List.nil_append]
      rfl
    rw [e] at s2
    simp only [blocks_cons, List.length_cons, List.replicate_succ, List.append_assoc,
      List.cons_append, List.nil_append] at s1 s2 ⊢
    exact s1.trans s2

/-! ## Stage two: copying the production -/

/-- From the end of stage one to the copying loop. The `c` after the first
    symbol's code becomes a `1`, and the head crosses the marked zone to the
    code of the production. -/
theorem toCopy (F : List (Fin 9)) (hF : F.all isLB = true) (Rest R : List (Fin 9)) :
    Reaches machine (.running q1 (Tape.atR (F ++ Rest) (C :: R)))
      (.running q2 (Tape.atL Rest ((F.map (machine.write q2)).reverse ++ IR :: R))) := by
  have s1 := Reaches.atR_left machine (q := q1) (a := C) (w := IR) (q' := q2) rfl (F ++ Rest) R
  have s2 := Reaches.sweepL machine q2 F (all_imp hF (by decide)) Rest (IR :: R)
  tape_nf []
  exact s1.trans s2

/-- Copy one `1`: mark it in the production code, cross to the right end,
    write a `1` there and come back. -/
theorem copy1 (Mid : List (Fin 9)) (hMid : Mid.all ok2 = true) (Rest : List (Fin 9)) :
    Reaches machine (.running q2 (Tape.atL (I :: Rest) Mid))
      (.running q2 (Tape.atL Rest (IR :: Mid.map arr ++ [IR]))) := by
  have s1 := Reaches.atL_right machine (q := q2) (a := I) (w := IL) (q' := q2) rfl Rest Mid
  have s2 := Reaches.sweepR machine q2 Mid (all_imp hMid (by decide)) (IL :: Rest) []
  have s3 := Reaches.atR_nil_left machine (q := q2) (w := IR) (q' := q2) rfl
    (Mid.reverse.map (machine.write q2) ++ IL :: Rest)
  have hxs : (Mid.reverse.map (machine.write q2) ++ [IL]).all (machine.loops .L q2) = true :=
    all_append_of (all_map_of (all_reverse_of hMid) (by decide)) (by decide)
  have s4 := Reaches.sweepL machine q2 (Mid.reverse.map (machine.write q2) ++ [IL]) hxs Rest [IR]
  have h : (Mid.map (machine.write q2)).map (machine.write q2) = Mid.map arr := by
    rw [List.map_map]
    exact map_congr_of_all hMid (by decide)
  tape_nf [h]
  exact s1.trans (s2.trans (s3.trans s4))

/-- Copy a run of `1`s. -/
theorem copyN (j : Nat) (Mid : List (Fin 9)) (hMid : Mid.all ok2 = true) (Rest : List (Fin 9)) :
    Reaches machine (.running q2 (Tape.atL (replicate (j + 1) I ++ Rest) Mid))
      (.running q2 (Tape.atL Rest
        (replicate (j + 1) IR ++ Mid.map arr ++ replicate (j + 1) IR))) := by
  induction j generalizing Mid with
  | zero => exact copy1 Mid hMid Rest
  | succ j ih =>
    have s1 := copy1 Mid hMid (replicate (j + 1) I ++ Rest)
    have hMid' : (IR :: Mid.map arr ++ [IR]).all ok2 = true :=
      all_append_of (all_cons_of (by decide) (all_map_of hMid (by decide))) (by decide)
    have s2 := ih (IR :: Mid.map arr ++ [IR]) hMid'
    have h : (Mid.map arr).map arr = Mid.map arr := by
      rw [List.map_map]
      exact List.map_congr_left fun a _ => (by decide : ∀ a : Fin 9, (arr ∘ arr) a = arr a) a
    simp only [List.replicate_succ] at s1 s2 ⊢
    tape_nf [h]
    exact s1.trans s2

/-- Close a symbol: on `bb` the head writes a `c` at the right end, and on the
    way there and back takes the arrows off everything it has copied. -/
theorem copyC (Mid : List (Fin 9)) (hMid : Mid.all isArr = true) (Rest : List (Fin 9)) :
    Reaches machine (.running q2 (Tape.atL (B :: B :: Rest) (Mid ++ [IR])))
      (.running q2 (Tape.atL Rest (BR :: BR :: (Mid ++ [IR]).map plp ++ [CR]))) := by
  have s1 := Reaches.atL_left machine (q := q2) (a := B) (w := BR) (q' := q3) rfl (B :: Rest)
    (Mid ++ [IR])
  have s2 := Reaches.atL_right machine (q := q3) (a := B) (w := CR) (q' := q1) rfl Rest
    (BR :: (Mid ++ [IR]))
  have h3 : (BR :: (Mid ++ [IR])).all (machine.loops .R q1) = true :=
    all_cons_of (by decide) (all_append_of (all_imp hMid (by decide)) (by decide))
  have s3 := Reaches.sweepR machine q1 (BR :: (Mid ++ [IR])) h3 (CR :: Rest) []
  have s4 := Reaches.atR_nil_left machine (q := q1) (w := CR) (q' := q1) rfl
    ((BR :: (Mid ++ [IR])).reverse.map (machine.write q1) ++ CR :: Rest)
  have s5 := Reaches.atL_left machine (q := q1) (a := CL) (w := I) (q' := q3) rfl
    ((Mid.reverse.map (machine.write q1) ++ [BL]) ++ CR :: Rest) [CR]
  have h6 : (Mid.reverse.map (machine.write q1) ++ [BL]).all (machine.loops .L q3) = true :=
    all_append_of (all_map_of (all_reverse_of hMid) (by decide)) (by decide)
  have s6 := Reaches.sweepL machine q3 (Mid.reverse.map (machine.write q1) ++ [BL]) h6
    (CR :: Rest) [I, CR]
  have s7 := Reaches.atL_left machine (q := q3) (a := CR) (w := BR) (q' := q2) rfl Rest
    ((Mid.reverse.map (machine.write q1) ++ [BL]).reverse.map (machine.write q3) ++ [I, CR])
  have h : (Mid.map (machine.write q1)).map (machine.write q3) = Mid.map plp := by
    rw [List.map_map]
    exact map_congr_of_all hMid (by decide)
  tape_nf [h]
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))

/-- Copy one symbol of the production: its `1`s, then the closing `c`. -/
theorem block (j : Nat) (Mid : List (Fin 9)) (hMid : Mid.all ok2 = true) (Rest : List (Fin 9)) :
    Reaches machine (.running q2 (Tape.atL (replicate (j + 1) I ++ B :: B :: Rest) Mid))
      (.running q2 (Tape.atL Rest
        (BR :: BR :: replicate (j + 1) I ++ Mid.map plp ++ replicate (j + 1) I ++ [CR]))) := by
  have s1 := copyN j Mid hMid (B :: B :: Rest)
  have hM' : (replicate (j + 1) IR ++ Mid.map arr ++ replicate j IR).all isArr = true :=
    all_append_of (all_append_of (all_replicate_of (by decide) _) (all_map_of hMid (by decide)))
      (all_replicate_of (by decide) _)
  have s2 := copyC (replicate (j + 1) IR ++ Mid.map arr ++ replicate j IR) hM' Rest
  have h : (Mid.map arr).map plp = Mid.map plp := by
    rw [List.map_map]
    exact map_congr_of_all hMid (by decide)
  simp only [List.replicate_succ] at s1 s2 ⊢
  tape_nf [h]
  exact s1.trans s2

/-- The code of a production as stage two reads it: for each symbol its `1`s
    and `bb`. -/
def prodBlocks (ns : List Nat) : List (Fin 9) := ns.flatMap fun n => replicate n I ++ [B, B]

theorem prodBlocks_nil : prodBlocks [] = [] := rfl

theorem prodBlocks_cons (n : Nat) (ns : List Nat) :
    prodBlocks (n :: ns) = replicate n I ++ B :: B :: prodBlocks ns := by
  simp [prodBlocks]

/-- What copying a production appends to the word: the codes of its symbols,
    separated by `c`, with an arrow on the last `c`. -/
def appNs : List Nat → List (Fin 9)
  | [] => []
  | [n] => replicate n I ++ [CR]
  | n :: m :: ns => replicate n I ++ C :: appNs (m :: ns)

/-- Stage two for a whole production. -/
theorem prodCopy (ns : List Nat) (hpos : ∀ n ∈ ns, 0 < n) (hne : ns ≠ [])
    (Mid : List (Fin 9)) (hMid : Mid.all ok2 = true) (Rest : List (Fin 9)) :
    Reaches machine (.running q2 (Tape.atL (prodBlocks ns ++ Rest) Mid))
      (.running q2 (Tape.atL Rest
        (((prodBlocks ns).map plR).reverse ++ Mid.map plp ++ appNs ns))) := by
  induction ns generalizing Mid with
  | nil => exact absurd rfl hne
  | cons n ns ih =>
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 :=
      ⟨n - 1, by have := hpos n List.mem_cons_self; omega⟩
    cases ns with
    | nil =>
      have s1 := block j Mid hMid Rest
      simp only [prodBlocks_cons, prodBlocks_nil, appNs] at s1 ⊢
      tape_nf []
      exact s1
    | cons m ns =>
      have s1 := block j Mid hMid (prodBlocks (m :: ns) ++ Rest)
      have hMid' : (BR :: BR :: replicate (j + 1) I ++ Mid.map plp ++ replicate (j + 1) I ++
          [CR]).all ok2 = true :=
        all_append_of (all_append_of (all_append_of
          (all_cons_of (by decide) (all_cons_of (by decide) (all_replicate_of (by decide) _)))
          (all_map_of hMid (by decide))) (all_replicate_of (by decide) _)) (by decide)
      have s2 := ih (fun n hn => hpos n (List.mem_cons_of_mem _ hn)) (by simp) _ hMid'
      simp only [prodBlocks_cons (j + 1), appNs] at s1 s2 ⊢
      tape_nf []
      exact s1.trans s2

/-! ## Stage three and halting -/

/-- Stage three. At the header `b1b` of the production the head turns and
    restores everything up to the first `c`, where the next cycle starts. -/
theorem finish (Y : List (Fin 9)) (hY : Y.all isIBR = true) (Rest T : List (Fin 9)) :
    Reaches machine (.running q2 (Tape.atL (B :: I :: B :: Rest) (Y ++ C :: T)))
      (.running q3 (Tape.atR (Y.reverse.map (machine.write q3) ++ B :: I :: B :: Rest)
        (C :: T))) := by
  have s1 := Reaches.atL_left machine (q := q2) (a := B) (w := BR) (q' := q3) rfl
    (I :: B :: Rest) (Y ++ C :: T)
  have s2 := Reaches.atL_right machine (q := q3) (a := I) (w := I) (q' := q3) rfl (B :: Rest)
    (BR :: (Y ++ C :: T))
  have s3 := Reaches.sweepR machine q3 (BR :: Y)
    (all_cons_of (by decide) (all_imp hY (by decide))) (I :: B :: Rest) (C :: T)
  tape_nf []
  exact s1.trans (s2.trans s3)

/-- On the code of the halting symbol the machine halts. -/
theorem haltEnd (X Mid : List (Fin 9)) :
    Halts machine (.running q2 (Tape.atL (B :: IR :: X) Mid)) := by
  have s1 := Reaches.atL_left machine (q := q2) (a := B) (w := BR) (q' := q3) rfl (IR :: X) Mid
  exact (s1.trans (Reaches.of_step rfl)).halts
    (step_atL_halt machine (q := q3) (a := IR) rfl X (BR :: Mid))

/-! ## One cycle, on lists -/

theorem all_prodBlocks (ns : List Nat) : (prodBlocks ns).all isIB = true := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [prodBlocks_cons]
    exact all_append_of (all_replicate_of (by decide) n)
      (all_cons_of (by decide) (all_cons_of (by decide) ih))

/-- A whole cycle. The blocks `as` are counted off against the first symbol's
    code, the production code `ns` behind them is copied to the end of the
    word, and the head comes to rest on the `c` that opens the third symbol.
    The first two symbols' cells have joined the run of `1`s in front of the
    production code. -/
theorem cycleCore (as ns : List Nat) (hpos : ∀ n ∈ ns, 0 < n) (hne : ns ≠ [])
    (Rest : List (Fin 9)) (n' : Nat) (E T' : List (Fin 9)) (hE : E.all ok2 = true)
    (hET : E.map plp ++ appNs ns = C :: T') :
    Reaches machine
      (.running q1 (Tape.atR (blocks as ++ (prodBlocks ns ++ B :: I :: B :: Rest))
        (replicate as.length I ++ C :: (replicate n' I ++ E))))
      (.running q3 (Tape.atR (replicate n' I ++ I :: (replicate as.length I ++
        (blocks as ++ (prodBlocks ns ++ B :: I :: B :: Rest)))) (C :: T'))) := by
  have hF : (replicate as.length IL ++ (blocks as).map toL).all isLB = true :=
    all_append_of (all_replicate_of (by decide) _) (all_map_of (all_blocks as) (by decide))
  have hMid : (((replicate as.length IL ++ (blocks as).map toL).map (machine.write q2)).reverse ++
      IR :: (replicate n' I ++ E)).all ok2 = true :=
    all_append_of (all_reverse_of (all_map_of hF (by decide)))
      (all_cons_of (by decide) (all_append_of (all_replicate_of (by decide) _) hE))
  have hY : (((prodBlocks ns).map plR).reverse ++
      (((replicate as.length IL ++ (blocks as).map toL).map (machine.write q2)).map plp).reverse ++
      I :: replicate n' I).all isIBR = true :=
    all_append_of (all_append_of
      (all_reverse_of (all_map_of (all_prodBlocks ns) (by decide)))
      (all_reverse_of (all_map_of (all_map_of hF (q := fun a => a == IR || a == BR) (by decide))
        (by decide))))
      (all_cons_of (by decide) (all_replicate_of (by decide) _))
  have s1 := stage1 as [] rfl (prodBlocks ns ++ B :: I :: B :: Rest) (C :: (replicate n' I ++ E))
  have s2 := toCopy (replicate as.length IL ++ (blocks as).map toL) hF
    (prodBlocks ns ++ B :: I :: B :: Rest) (replicate n' I ++ E)
  have s3 := prodCopy ns hpos hne _ hMid (B :: I :: B :: Rest)
  have s4 := finish _ hY Rest T'
  have h1 : ((((blocks as).map toL).map (machine.write q2)).map plp).map (machine.write q3) =
      blocks as := by
    simp only [List.map_map]
    exact map_eq_self_of_all (all_blocks as) (by decide)
  have h2 : ((prodBlocks ns).map plR).map (machine.write q3) = prodBlocks ns := by
    simp only [List.map_map]
    exact map_eq_self_of_all (all_prodBlocks ns) (by decide)
  tape_nf [h1, h2, hET]
  exact s1.trans (s2.trans (s3.trans s4))

/-- A cycle on the code of the halting symbol: the count runs through the
    whole production code and the machine halts on what lies behind it. -/
theorem haltCore (as : List Nat) (R : List (Fin 9)) :
    Halts machine (.running q1 (Tape.atR (blocks as ++ [B, IR]) (replicate as.length I ++ C :: R))) := by
  have hF : (replicate as.length IL ++ (blocks as).map toL).all isLB = true :=
    all_append_of (all_replicate_of (by decide) _) (all_map_of (all_blocks as) (by decide))
  have s1 := stage1 as [] rfl [B, IR] (C :: R)
  have s2 := toCopy (replicate as.length IL ++ (blocks as).map toL) hF [B, IR] R
  have s3 := haltEnd []
    (((replicate as.length IL ++ (blocks as).map toL).map (machine.write q2)).reverse ++ IR :: R)
  tape_nf []
  exact s1.halts_of (s2.halts_of s3)

/-! ## The code of a 2-tag system -/

/-- The run lengths of the code of a production whose symbols have codes of
    lengths `ns`, as stage one counts them: `1ⁿ b b` for each symbol, then the
    header `b 1 b`. -/
def prodAs (ns : List Nat) : List Nat := ns.flatMap (fun n => [n, 0]) ++ [0, 1]

theorem prodAs_cons (n : Nat) (ns : List Nat) : prodAs (n :: ns) = n :: 0 :: prodAs ns := by
  simp [prodAs]

theorem blocks_prodAs (ns : List Nat) : blocks (prodAs ns) = prodBlocks ns ++ [B, I, B] := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [prodAs_cons, blocks_cons, blocks_cons, ih, prodBlocks_cons]
    simp

theorem length_prodAs (ns : List Nat) : (prodAs ns).length = 2 * ns.length + 2 := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [prodAs_cons]
    simp only [List.length_cons, ih]
    omega

/-- The code of a word whose symbols have codes of lengths `ns`: `c 1ⁿ` for
    each symbol, closed by a `c` with a right arrow. -/
def encWord (ns : List Nat) : List (Fin 9) := ns.flatMap (fun n => C :: replicate n I) ++ [CR]

theorem encWord_cons (n : Nat) (ns : List Nat) :
    encWord (n :: ns) = C :: (replicate n I ++ encWord ns) := by
  simp [encWord]

theorem all_encWord (ns : List Nat) : (encWord ns).all ok2 = true := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [encWord_cons]
    exact all_cons_of (by decide) (all_append_of (all_replicate_of (by decide) n) ih)

theorem encWord_eq_cons (ns : List Nat) (h : ns ≠ []) : ∃ T, encWord ns = C :: T := by
  cases ns with
  | nil => exact absurd rfl h
  | cons n ns => exact ⟨_, encWord_cons n ns⟩

theorem cons_appNs (ms : List Nat) (h : ms ≠ []) : C :: appNs ms = encWord ms := by
  induction ms with
  | nil => exact absurd rfl h
  | cons m ms ih =>
    cases ms with
    | nil => simp [appNs, encWord]
    | cons m' ms => rw [appNs, encWord_cons, ← ih (by simp)]

/-- The old word with its arrow taken off, followed by what a production
    appends, is the code of the new word. -/
theorem map_plp_encWord (ns ms : List Nat) (h : ms ≠ []) :
    (encWord ns).map plp ++ appNs ms = encWord (ns ++ ms) := by
  induction ns with
  | nil => exact cons_appNs ms h
  | cons n ns ih =>
    rw [List.cons_append, encWord_cons, encWord_cons, ← ih]
    simp [plp_C, plp_I]

section Encoding

variable {k : Nat} (S : TwoTag (Fin k))

/-- The production of the symbol numbered `i`, empty if it has none. -/
def prodAt (i : Nat) : List (Fin k) := if h : i < k then S.out ⟨i, h⟩ else []

/-- The length `N` of the unary code of the symbol numbered `i`: `N₀ = 1` and
    `Nᵢ₊₁ = Nᵢ + 2 mᵢ + 2`, where `mᵢ` is the length of the production of
    symbol `i`. It is the number of `b`s in the codes of the productions of
    the symbols before `i`, plus one. -/
def codeLen : Nat → Nat
  | 0 => 1
  | i + 1 => codeLen i + 2 * (prodAt S i).length + 2

/-- The code lengths of the symbols of a word. -/
def codes (w : List (Fin k)) : List Nat := w.map fun x => codeLen S x.val

/-- The run lengths of the codes of the productions of symbols `0, …, r - 1`,
    the nearest to the word first. -/
def tailAs : Nat → List Nat
  | 0 => []
  | r + 1 => tailAs r ++ prodAs (codes S (prodAt S r))

/-- Everything left of the word, nearest cell first: `z` cells of `1` left by
    the symbols already read, the code `b` that ends the count for symbol `0`,
    the codes of the productions, and the pair on which the machine halts. -/
def leftTape (z : Nat) : List (Fin 9) :=
  replicate z I ++ B :: (blocks (tailAs S (k - 1)) ++ [B, IR])

/-- The configuration at the start of a cycle: state `q3` on the first `c` of
    the code of the word. -/
def startCfg (z : Nat) (w : List (Fin k)) : Config 3 9 :=
  .running q3 (Tape.atR (leftTape S z) (encWord (codes S w)))

/-- The tape for a 2-tag system and a start word. -/
def encodeTape (w : List (Fin k)) : Tape 9 := Tape.atR (leftTape S 0) (encWord (codes S w))

theorem codeLen_pos (i : Nat) : 0 < codeLen S i := by
  cases i with
  | zero => exact Nat.one_pos
  | succ i => rw [codeLen]; omega

theorem codes_pos (w : List (Fin k)) : ∀ n ∈ codes S w, 0 < n := by
  intro n hn
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hn
  exact codeLen_pos S _

theorem length_tailAs (r : Nat) : (tailAs S r).length + 1 = codeLen S r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [tailAs, codeLen, List.length_append, length_prodAs, codes, List.length_map]
    omega

theorem tailAs_split (r n : Nat) (h : r ≤ n) : ∃ T, tailAs S n = tailAs S r ++ T := by
  induction n with
  | zero =>
    have : r = 0 := by omega
    subst this
    exact ⟨[], by simp⟩
  | succ n ih =>
    by_cases hr : r = n + 1
    · subst hr
      exact ⟨[], by simp⟩
    · obtain ⟨T, hT⟩ := ih (by omega)
      exact ⟨T ++ prodAs (codes S (prodAt S n)), by rw [tailAs, hT, List.append_assoc]⟩

theorem cons_leftTape (z : Nat) : I :: leftTape S z = leftTape S (z + 1) := by
  simp [leftTape, List.replicate_succ]

theorem replicate_append_leftTape (a z : Nat) :
    replicate a I ++ leftTape S z = leftTape S (a + z) := by
  simp [leftTape, ← List.append_assoc, List.replicate_append_replicate]

/-- The first step of a cycle takes the `c` that opens the word. -/
theorem step_startCfg (z : Nat) (y y' : Fin k) (rest : List (Fin k)) :
    step machine (startCfg S z (y :: y' :: rest)) =
      .running q1 (Tape.atR (I :: leftTape S z) (replicate (codeLen S y.val) I ++
        C :: (replicate (codeLen S y'.val) I ++ encWord (codes S rest)))) := by
  have hw : encWord (codes S (y :: y' :: rest)) = C :: (replicate (codeLen S y.val) I ++
      C :: (replicate (codeLen S y'.val) I ++ encWord (codes S rest))) := by
    simp [codes, encWord_cons]
  show step machine (.running q3 (Tape.atR (leftTape S z) (encWord (codes S (y :: y' :: rest))))) = _
  rw [hw]
  exact step_atR_right machine (q := q3) (a := C) (w := I) (q' := q1) rfl _ _

/-- One step of the tag system is one cycle of the machine. -/
theorem cycle (z : Nat) (y y' : Fin k) (rest p : List (Fin k)) (hp : S.prod y = some p)
    (hne : p ≠ []) (hy : y.val + 1 < k) :
    ∃ z' j, 0 < j ∧ iter (step machine) j (startCfg S z (y :: y' :: rest)) =
      startCfg S z' (rest ++ p) := by
  obtain ⟨T, hT⟩ := tailAs_split S (y.val + 1) (k - 1) (by omega)
  have hpa : prodAt S y.val = p := by simp [prodAt, TwoTag.out, hp]
  have hcp : codes S p ≠ [] := by simpa [codes] using hne
  obtain ⟨T', hT'⟩ := encWord_eq_cons (codes S (rest ++ p)) (by simp [codes, hne])
  have hET : (encWord (codes S rest)).map plp ++ appNs (codes S p) = C :: T' := by
    rw [map_plp_encWord _ _ hcp, ← hT']
    simp [codes]
  have core := cycleCore ((z + 1) :: tailAs S y.val) (codes S p) (codes_pos S p) hcp
    (blocks T ++ [B, IR]) (codeLen S y'.val) (encWord (codes S rest)) T' (all_encWord _) hET
  have hleft : blocks ((z + 1) :: tailAs S y.val) ++
      (prodBlocks (codes S p) ++ B :: I :: B :: (blocks T ++ [B, IR])) = I :: leftTape S z := by
    simp [leftTape, hT, tailAs, hpa, blocks_append, blocks_cons, blocks_prodAs,
      List.replicate_succ]
  have hlen : ((z + 1) :: tailAs S y.val).length = codeLen S y.val := by
    rw [List.length_cons]
    exact length_tailAs S y.val
  have hend : replicate (codeLen S y'.val) I ++ I :: (replicate (codeLen S y.val) I ++
      (I :: leftTape S z)) =
      leftTape S (codeLen S y'.val + (codeLen S y.val + (z + 1) + 1)) := by
    rw [cons_leftTape, replicate_append_leftTape, cons_leftTape, replicate_append_leftTape]
  rw [hleft, hlen, hend, ← hT'] at core
  exact ⟨_, Reaches.iter_pos (step_startCfg S z y y' rest) core⟩

/-- On a word that starts with the halting symbol the machine halts. -/
theorem halting (z : Nat) (y y' : Fin k) (rest : List (Fin k)) (hy : y.val + 1 = k) :
    Halts machine (startCfg S z (y :: y' :: rest)) := by
  have core := haltCore ((z + 1) :: tailAs S y.val)
    (replicate (codeLen S y'.val) I ++ encWord (codes S rest))
  have hk : k - 1 = y.val := by omega
  have hleft : blocks ((z + 1) :: tailAs S y.val) ++ [B, IR] = I :: leftTape S z := by
    simp [leftTape, hk, blocks_cons, List.replicate_succ]
  have hlen : ((z + 1) :: tailAs S y.val).length = codeLen S y.val := by
    rw [List.length_cons]
    exact length_tailAs S y.val
  rw [hleft, hlen] at core
  exact (Reaches.of_step (step_startCfg S z y y' rest)).halts_of core

/-- The machine halts on the code of a 2-tag system in normal form exactly
    when the system halts. -/
theorem halts_iff (w : List (Fin k)) (h : S.Normal w) :
    HaltsFrom machine q3 (encodeTape S w) ↔ S.Halts w := by
  rw [TwoTag.halts_iff_iter]
  show Halts machine (startCfg S 0 w) ↔ _
  rw [halts_iff_iter]
  refine halts_iff_of_simulation S.step (step machine) S.isHalted Config.isHalted
    (fun w c => S.NeverShort w ∧ ∃ z, c = startCfg S z w) (isHalted_step machine) ?_ ?_ ?_
    ⟨h.neverShort, 0, rfl⟩
  · rintro w c ⟨hns, z, rfl⟩ hw
    rw [← halts_iff_iter]
    have h2 := hns 0
    match w, h2, hw with
    | y :: y' :: rest, _, hw =>
      have hy : S.prod y = none := by simpa [TwoTag.isHalted] using hw
      exact halting S z y y' rest ((h.halt_iff y).mp hy)
  · rintro w c ⟨_, z, rfl⟩ hc
    exact absurd hc (by simp [startCfg, Config.isHalted])
  · rintro w c ⟨hns, z, rfl⟩ hw
    have h2 := hns 0
    match w, h2, hns, hw with
    | y :: y' :: rest, _, hns, hw =>
      cases hp : S.prod y with
      | none => simp [TwoTag.isHalted, hp] at hw
      | some p =>
        have hy : y.val + 1 < k := by
          have h1 : ¬ (y.val + 1 = k) := fun e => by
            have := (h.halt_iff y).mpr e
            rw [hp] at this
            exact absurd this (by simp)
          have := y.isLt
          omega
        obtain ⟨z', j, hj, hrun⟩ := cycle S z y y' rest p hp (h.prod_ne_nil y p hp) hy
        have hstep : S.step (y :: y' :: rest) = rest ++ p := by simp [TwoTag.step, hp]
        refine ⟨j, hj, ?_, z', ?_⟩
        · intro i
          exact hns (i + 1)
        · rw [hrun, hstep]

end Encoding

/-! ## The witness -/

/-- The machine simulates every 2-tag system in normal form, from one start
    state. -/
def tagWitness : UniformTwoTagUTMWitness machine fun _ S w => S.Normal w where
  startState := q3
  encodeTape S w := encodeTape S w
  correct S w h := halts_iff S w h

/-- Kudlek and Rogozhin's machine with 3 states and 9 symbols is a standard
    universal Turing machine, with one start state for every encoded input. -/
def uniformWitness : UniformUTMWitness machine := tagWitness.toUniformOfNormal

/-- The same as a `StandardUTMWitness`. -/
def witness : StandardUTMWitness machine := uniformWitness.toStandard

/-! ## A run -/

namespace Example

/-- Rogozhin's example: `a₀ → a₁ a₀ a₂`, `a₁ → a₀`, and `a₂` halts. -/
def sys : TwoTag (Fin 3) where
  prod i := match i.val with
    | 0 => some [1, 0, 2]
    | 1 => some [0]
    | _ => none

/-- On `a₁ a₀ a₀` the system halts after three steps, at `a₂ a₀`. -/
example : sys.run 3 [1, 0, 0] = [2, 0] ∧ sys.isHalted (sys.run 2 [1, 0, 0]) = false ∧
    sys.isHalted (sys.run 3 [1, 0, 0]) = true := by
  decide +kernel

/-- The tape for it: `1→ b`, the two production codes and `b` to the left of
    the head, and `c 1⁹ c 1 c 1 c→` from the head on. -/
example : (encodeTape sys [1, 0, 0]).left.reverse.map (·.val) =
      [2, 3] ++ [3, 1, 3, 3, 3, 1] ++
        ([3, 1, 3] ++ (3 :: 3 :: replicate 13 1) ++ [3, 3, 1] ++ (3 :: 3 :: replicate 9 1)) ++ [3] ∧
    ((encodeTape sys [1, 0, 0]).head :: (encodeTape sys [1, 0, 0]).right).map (·.val) =
      6 :: replicate 9 1 ++ [6, 1, 6, 1, 8] := by
  decide +kernel

/-- The machine halts on it after exactly 6068 steps. -/
example : (run machine 6067 (.running q3 (encodeTape sys [1, 0, 0]))).isHalted = false ∧
    (run machine 6068 (.running q3 (encodeTape sys [1, 0, 0]))).isHalted = true := by
  decide +kernel

end Example

end M3N9

end Utmost
