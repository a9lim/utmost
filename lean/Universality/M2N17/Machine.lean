import Universality.M2N17.Transform

/-!
# `MachineSpec` for the `(2,17)` machine

`machineSpec` proves `M2N17.MachineSpec`: the machine halts on the tape of a
family program exactly when the program halts, on every run all of whose
steps are legal.

One step of the program is one cycle of the machine (`cycle`). The count
(`stage1`) spends one `1` of the first address for each `b` it marks, and so
reaches the cell the address names; legality says every terminator it
crosses is fresh. The copy (`prodCopy`) appends the cell and the cells after
it in its family to the word, and at the terminator toggles the far cell
(`closeB`), which is the one place this machine differs from the `(2,18)`
one. The last stage (`finish`, `reopen`) restores the program and drops the
two addresses read. On a halting address the count runs into the wall
(`halting`).
-/

namespace Utmost

namespace M2N17

open List (replicate)

/-! ## Classes of symbols and the maps the stages apply -/

/-- `1` or `b` with a left arrow: the program as the count leaves it. -/
def isLB (a : Fin 17) : Bool := a == IL || a == BL

/-- `1` or `b`: the program at rest. -/
def isIB (a : Fin 17) : Bool := a == I || a == B

/-- `1` or `c`: the word at rest. -/
def isIC (a : Fin 17) : Bool := a == I || a == C

/-- The symbols state `q2` crosses on its way right while it copies. -/
def ok2 (a : Fin 17) : Bool := a == I || a == IR || a == BR || a == C || a == CR

/-- A symbol with a right arrow. -/
def isArr (a : Fin 17) : Bool := a == IR || a == BR || a == CR

/-- What the last stage restores to the program and the filler. -/
def isJD (a : Fin 17) : Bool := a == JR || a == DR

/-- What the last stage restores to the word. -/
def isJE (a : Fin 17) : Bool := a == JR || a == ER

def toL (a : Fin 17) : Fin 17 := if a = I then IL else if a = B then BL else a

def arr (a : Fin 17) : Fin 17 := if a = I then IR else if a = C then CR else a

def plp (a : Fin 17) : Fin 17 := if a = IR then I else if a = CR then C else a

def mk (a : Fin 17) : Fin 17 := if a = IR then JR else if a = BR then DR else if a = CR then ER else a

def mk' (a : Fin 17) : Fin 17 :=
  if a = I ∨ a = IR then JR else if a = B ∨ a = BR then DR else if a = C ∨ a = CR then ER else a

def pl (a : Fin 17) : Fin 17 := if a = JR then I else if a = DR then B else if a = ER then C else a

/-! ## What each state writes -/

theorem write_q1_IL : machine.write q1 IL = C2 := rfl
theorem write_q1_I : machine.write q1 I = C2 := rfl
theorem write_q1_IR : machine.write q1 IR = JL := rfl
theorem write_q1_JR : machine.write q1 JR = I := rfl
theorem write_q1_JL : machine.write q1 JL = JR := rfl
theorem write_q1_B : machine.write q1 B = BL := rfl
theorem write_q1_BR : machine.write q1 BR = DL := rfl
theorem write_q1_BL : machine.write q1 BL = B := rfl
theorem write_q1_DR : machine.write q1 DR = B := rfl
theorem write_q1_DL : machine.write q1 DL = DR := rfl
theorem write_q1_B2 : machine.write q1 B2 = DR := rfl
theorem write_q1_C : machine.write q1 C = IR := rfl
theorem write_q1_CR : machine.write q1 CR = CL := rfl
theorem write_q1_CL : machine.write q1 CL = ER := rfl
theorem write_q1_ER : machine.write q1 ER = EL := rfl
theorem write_q1_C2 : machine.write q1 C2 = IL := rfl
theorem write_q2_IL : machine.write q2 IL = IR := rfl
theorem write_q2_I : machine.write q2 I = IL := rfl
theorem write_q2_IR : machine.write q2 IR = IL := rfl
theorem write_q2_JR : machine.write q2 JR = JL := rfl
theorem write_q2_JL : machine.write q2 JL = I := rfl
theorem write_q2_B : machine.write q2 B = B2 := rfl
theorem write_q2_BR : machine.write q2 BR = BL := rfl
theorem write_q2_BL : machine.write q2 BL = BR := rfl
theorem write_q2_DR : machine.write q2 DR = DL := rfl
theorem write_q2_DL : machine.write q2 DL = BR := rfl
theorem write_q2_B2 : machine.write q2 B2 = B := rfl
theorem write_q2_C : machine.write q2 C = CL := rfl
theorem write_q2_CR : machine.write q2 CR = CL := rfl
theorem write_q2_CL : machine.write q2 CL = CR := rfl
theorem write_q2_ER : machine.write q2 ER = C2 := rfl
theorem write_q2_EL : machine.write q2 EL = C2 := rfl
theorem write_q2_C2 : machine.write q2 C2 = C := rfl

theorem toL_IL : toL IL = IL := rfl
theorem toL_I : toL I = IL := rfl
theorem toL_IR : toL IR = IR := rfl
theorem toL_JR : toL JR = JR := rfl
theorem toL_JL : toL JL = JL := rfl
theorem toL_B : toL B = BL := rfl
theorem toL_BR : toL BR = BR := rfl
theorem toL_BL : toL BL = BL := rfl
theorem toL_DR : toL DR = DR := rfl
theorem toL_DL : toL DL = DL := rfl
theorem toL_B2 : toL B2 = B2 := rfl
theorem toL_C : toL C = C := rfl
theorem toL_CR : toL CR = CR := rfl
theorem toL_CL : toL CL = CL := rfl
theorem toL_ER : toL ER = ER := rfl
theorem toL_EL : toL EL = EL := rfl
theorem toL_C2 : toL C2 = C2 := rfl
theorem arr_IL : arr IL = IL := rfl
theorem arr_I : arr I = IR := rfl
theorem arr_IR : arr IR = IR := rfl
theorem arr_JR : arr JR = JR := rfl
theorem arr_JL : arr JL = JL := rfl
theorem arr_B : arr B = B := rfl
theorem arr_BR : arr BR = BR := rfl
theorem arr_BL : arr BL = BL := rfl
theorem arr_DR : arr DR = DR := rfl
theorem arr_DL : arr DL = DL := rfl
theorem arr_B2 : arr B2 = B2 := rfl
theorem arr_C : arr C = CR := rfl
theorem arr_CR : arr CR = CR := rfl
theorem arr_CL : arr CL = CL := rfl
theorem arr_ER : arr ER = ER := rfl
theorem arr_EL : arr EL = EL := rfl
theorem arr_C2 : arr C2 = C2 := rfl
theorem plp_IL : plp IL = IL := rfl
theorem plp_I : plp I = I := rfl
theorem plp_IR : plp IR = I := rfl
theorem plp_JR : plp JR = JR := rfl
theorem plp_JL : plp JL = JL := rfl
theorem plp_B : plp B = B := rfl
theorem plp_BR : plp BR = BR := rfl
theorem plp_BL : plp BL = BL := rfl
theorem plp_DR : plp DR = DR := rfl
theorem plp_DL : plp DL = DL := rfl
theorem plp_B2 : plp B2 = B2 := rfl
theorem plp_C : plp C = C := rfl
theorem plp_CR : plp CR = C := rfl
theorem plp_CL : plp CL = CL := rfl
theorem plp_ER : plp ER = ER := rfl
theorem plp_EL : plp EL = EL := rfl
theorem plp_C2 : plp C2 = C2 := rfl
theorem mk_IL : mk IL = IL := rfl
theorem mk_I : mk I = I := rfl
theorem mk_IR : mk IR = JR := rfl
theorem mk_JR : mk JR = JR := rfl
theorem mk_JL : mk JL = JL := rfl
theorem mk_B : mk B = B := rfl
theorem mk_BR : mk BR = DR := rfl
theorem mk_BL : mk BL = BL := rfl
theorem mk_DR : mk DR = DR := rfl
theorem mk_DL : mk DL = DL := rfl
theorem mk_B2 : mk B2 = B2 := rfl
theorem mk_C : mk C = C := rfl
theorem mk_CR : mk CR = ER := rfl
theorem mk_CL : mk CL = CL := rfl
theorem mk_ER : mk ER = ER := rfl
theorem mk_EL : mk EL = EL := rfl
theorem mk_C2 : mk C2 = C2 := rfl
theorem mkp_IL : mk' IL = IL := rfl
theorem mkp_I : mk' I = JR := rfl
theorem mkp_IR : mk' IR = JR := rfl
theorem mkp_JR : mk' JR = JR := rfl
theorem mkp_JL : mk' JL = JL := rfl
theorem mkp_B : mk' B = DR := rfl
theorem mkp_BR : mk' BR = DR := rfl
theorem mkp_BL : mk' BL = BL := rfl
theorem mkp_DR : mk' DR = DR := rfl
theorem mkp_DL : mk' DL = DL := rfl
theorem mkp_B2 : mk' B2 = B2 := rfl
theorem mkp_C : mk' C = ER := rfl
theorem mkp_CR : mk' CR = ER := rfl
theorem mkp_CL : mk' CL = CL := rfl
theorem mkp_ER : mk' ER = ER := rfl
theorem mkp_EL : mk' EL = EL := rfl
theorem mkp_C2 : mk' C2 = C2 := rfl
theorem pl_IL : pl IL = IL := rfl
theorem pl_I : pl I = I := rfl
theorem pl_IR : pl IR = IR := rfl
theorem pl_JR : pl JR = I := rfl
theorem pl_JL : pl JL = JL := rfl
theorem pl_B : pl B = B := rfl
theorem pl_BR : pl BR = BR := rfl
theorem pl_BL : pl BL = BL := rfl
theorem pl_DR : pl DR = B := rfl
theorem pl_DL : pl DL = DL := rfl
theorem pl_B2 : pl B2 = B2 := rfl
theorem pl_C : pl C = C := rfl
theorem pl_CR : pl CR = CR := rfl
theorem pl_CL : pl CL = CL := rfl
theorem pl_ER : pl ER = C := rfl
theorem pl_EL : pl EL = EL := rfl
theorem pl_C2 : pl C2 = C2 := rfl

/-- Bring every tape in the context to one normal form: appends nested to the
    right, reversals and maps pushed to the leaves, and the symbols a state
    writes computed. Extra rewrite rules go in the brackets. -/
local macro "tape_nf" "[" rules:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_reverse,
    List.reverse_replicate, List.map_append, List.map_cons, List.map_nil, List.map_reverse,
    List.map_replicate, replicate_append_cons,
    write_q1_IL, write_q1_I, write_q1_IR, write_q1_JR, write_q1_JL, write_q1_B, write_q1_BR,
    write_q1_BL, write_q1_DR, write_q1_DL, write_q1_B2, write_q1_C, write_q1_CR, write_q1_CL,
    write_q1_ER, write_q1_C2, write_q2_IL, write_q2_I, write_q2_IR, write_q2_JR, write_q2_JL,
    write_q2_B, write_q2_BR, write_q2_BL, write_q2_DR, write_q2_DL, write_q2_B2, write_q2_C,
    write_q2_CR, write_q2_CL, write_q2_ER, write_q2_EL, write_q2_C2,
    toL_IL, toL_I, toL_IR, toL_JR, toL_JL, toL_B, toL_BR, toL_BL, toL_DR, toL_DL, toL_B2, toL_C,
    toL_CR, toL_CL, toL_ER, toL_EL, toL_C2, arr_IL, arr_I, arr_IR, arr_JR, arr_JL, arr_B, arr_BR,
    arr_BL, arr_DR, arr_DL, arr_B2, arr_C, arr_CR, arr_CL, arr_ER, arr_EL, arr_C2, plp_IL, plp_I,
    plp_IR, plp_JR, plp_JL, plp_B, plp_BR, plp_BL, plp_DR, plp_DL, plp_B2, plp_C, plp_CR, plp_CL,
    plp_ER, plp_EL, plp_C2, mk_IL, mk_I, mk_IR, mk_JR, mk_JL, mk_B, mk_BR, mk_BL, mk_DR, mk_DL,
    mk_B2, mk_C, mk_CR, mk_CL, mk_ER, mk_EL, mk_C2, mkp_IL, mkp_I, mkp_IR, mkp_JR, mkp_JL, mkp_B,
    mkp_BR, mkp_BL, mkp_DR, mkp_DL, mkp_B2, mkp_C, mkp_CR, mkp_CL, mkp_ER, mkp_EL, mkp_C2, pl_IL,
    pl_I, pl_IR, pl_JR, pl_JL, pl_B, pl_BR, pl_BL, pl_DR, pl_DL, pl_B2, pl_C, pl_CR, pl_CL,
    pl_ER, pl_EL, pl_C2, $rules,*] at *)

/-! ## Stage one: counting off the first address -/

/-- One count. The head takes a `1` from the word, crosses the marked zone `F`
    and the `1`s beyond it to the next `b`, marks it, and comes back. -/
theorem zigzag (F : List (Fin 17)) (hF : F.all isLB = true) (a : Nat) (Rest R : List (Fin 17)) :
    Reaches machine (.running q1 (Tape.atR (F ++ replicate a I ++ B :: Rest) (I :: R)))
      (.running q1 (Tape.atR (IL :: F ++ replicate a IL ++ BL :: Rest) R)) := by
  have hxs : (F ++ replicate a I).all (machine.loops .L q1) = true :=
    all_append_of (all_imp hF (by decide)) (all_replicate_of (by decide) a)
  have hys : ((F ++ replicate a I).reverse.map (machine.write q1) ++ [C2]).all
      (machine.loops .R q1) = true :=
    all_append_of (all_map_of (all_reverse_of
      (all_append_of (all_imp hF (q := fun a => isLB a || a == I) (by decide))
        (all_replicate_of (by decide) a))) (by decide)) (by decide)
  have s1 := Reaches.atR_left machine (q := q1) (a := I) (w := C2) (q' := q1) rfl
    (F ++ replicate a I ++ B :: Rest) R
  have s2 := Reaches.sweepL machine q1 (F ++ replicate a I) hxs (B :: Rest) (C2 :: R)
  have s3 := Reaches.atL_right machine (q := q1) (a := B) (w := BL) (q' := q1) rfl Rest
    ((F ++ replicate a I).reverse.map (machine.write q1) ++ C2 :: R)
  have s4 := Reaches.sweepR machine q1 ((F ++ replicate a I).reverse.map (machine.write q1) ++ [C2])
    hys (BL :: Rest) R
  have e : ((F ++ replicate a I).reverse.map (machine.write q1) ++ [C2]).reverse.map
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

/-- Runs of `1`s closed by a `b` each: the program as the count sees it. -/
def blocks (as : List Nat) : List (Fin 17) := as.flatMap fun a => replicate a I ++ [B]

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
theorem stage1 (as : List Nat) (F : List (Fin 17)) (hF : F.all isLB = true)
    (Rest R : List (Fin 17)) :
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

/-! ## Stage two: copying from a cell to the end of its family -/

/-- From the end of stage one to the copying loop. The `c` after the first
    address becomes a `1`, and the head crosses the marked zone to the cell. -/
theorem toCopy (F : List (Fin 17)) (hF : F.all isLB = true) (Rest R : List (Fin 17)) :
    Reaches machine (.running q1 (Tape.atR (F ++ Rest) (C :: R)))
      (.running q2 (Tape.atL Rest ((F.map (machine.write q2)).reverse ++ IR :: R))) := by
  have s1 := Reaches.atR_left machine (q := q1) (a := C) (w := IR) (q' := q2) rfl (F ++ Rest) R
  have s2 := Reaches.sweepL machine q2 F (all_imp hF (by decide)) Rest (IR :: R)
  tape_nf []
  exact s1.trans s2

/-- Copy one `1`: mark it in the cell, cross to the right end, write a `1`
    there and come back. -/
theorem copy1 (Mid : List (Fin 17)) (hMid : Mid.all ok2 = true) (Rest : List (Fin 17)) :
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
theorem copyN (j : Nat) (Mid : List (Fin 17)) (hMid : Mid.all ok2 = true) (Rest : List (Fin 17)) :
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
      exact List.map_congr_left fun a _ => (by decide : ∀ a : Fin 17, (arr ∘ arr) a = arr a) a
    simp only [List.replicate_succ] at s1 s2 ⊢
    tape_nf [h]
    exact s1.trans s2

/-- `1₁`, `b₁` or `c₁` with a right arrow: a marked copy. -/
def isJDE (a : Fin 17) : Bool := a == JR || a == DR || a == ER

/-- At the `b` that ends a cell: the `b` becomes `b₂`, the head goes to the
    right end, writes `c₂` there, and comes back marking everything. -/
theorem mark (X : List (Fin 17)) (hX : X.all isArr = true) (L : List (Fin 17)) :
    Reaches machine (.running q2 (Tape.atL (B :: L) X))
      (.running q1 (Tape.atL (B2 :: L) (X.map mk ++ [C2]))) := by
  have s1 := Reaches.atL_right machine (q := q2) (a := B) (w := B2) (q' := q1) rfl L X
  have s2 := Reaches.sweepR machine q1 X (all_imp hX (by decide)) (B2 :: L) []
  have s3 := Reaches.atR_nil_left machine (q := q1) (w := C2) (q' := q1) rfl
    (X.reverse.map (machine.write q1) ++ B2 :: L)
  have hxs : (X.reverse.map (machine.write q1)).all (machine.loops .L q1) = true :=
    all_map_of (all_reverse_of hX) (by decide)
  have s4 := Reaches.sweepL machine q1 (X.reverse.map (machine.write q1)) hxs (B2 :: L) [C2]
  have h : (X.map (machine.write q1)).map (machine.write q1) = X.map mk := by
    rw [List.map_map]
    exact map_congr_of_all hX (by decide)
  tape_nf [h]
  exact s1.trans (s2.trans (s3.trans s4))

/-- The end of a cell that another cell follows: the `c₂` becomes a `c`, the
    marks come off, and the head is on the second `1` of the next cell. -/
theorem closeA (X : List (Fin 17)) (hX : X.all isArr = true) (Rest : List (Fin 17)) :
    Reaches machine (.running q2 (Tape.atL (B :: I :: Rest) X))
      (.running q2 (Tape.atL Rest (IR :: BR :: X.map plp ++ [C]))) := by
  have s0 := mark X hX (I :: Rest)
  have s1 := Reaches.atL_left machine (q := q1) (a := B2) (w := DR) (q' := q2) rfl (I :: Rest)
    (X.map mk ++ [C2])
  have s2 := Reaches.atL_right machine (q := q2) (a := I) (w := IL) (q' := q2) rfl Rest
    (DR :: (X.map mk ++ [C2]))
  have hY : (DR :: X.map mk).all isJDE = true :=
    all_cons_of (by decide) (all_map_of hX (by decide))
  have s3 := Reaches.sweepR machine q2 (DR :: X.map mk) (all_imp hY (by decide)) (IL :: Rest) [C2]
  have s4 := Reaches.atR_left machine (q := q2) (a := C2) (w := C) (q' := q2) rfl
    ((DR :: X.map mk).reverse.map (machine.write q2) ++ IL :: Rest) []
  have hxs : ((DR :: X.map mk).reverse.map (machine.write q2) ++ [IL]).all
      (machine.loops .L q2) = true :=
    all_append_of (all_map_of (all_reverse_of hY) (by decide)) (by decide)
  have s5 := Reaches.sweepL machine q2 ((DR :: X.map mk).reverse.map (machine.write q2) ++ [IL])
    hxs Rest [C]
  have h : ((X.map mk).map (machine.write q2)).map (machine.write q2) = X.map plp := by
    rw [List.map_map, List.map_map]
    exact map_congr_of_all hX (by decide)
  tape_nf [h]
  exact s0.trans (s1.trans (s2.trans (s3.trans (s4.trans s5))))

/-- The far cell of a terminator: `b` when fresh, `b₂` when stale. -/
def far : Bool → Fin 17
  | false => B
  | true => B2

/-- The end of the last cell of a family: the far cell of the terminator
    changes state, the near one is restored, and the head starts right. -/
theorem closeB (b : Bool) (X : List (Fin 17)) (hX : X.all isArr = true) (Rest : List (Fin 17)) :
    Reaches machine (.running q2 (Tape.atL (B :: far b :: Rest) X))
      (.running q1 (Tape.atR (B :: far (!b) :: Rest) (X.map mk ++ [C2]))) := by
  have s0 := mark X hX (far b :: Rest)
  have s1 := Reaches.atL_left machine (q := q1) (a := B2) (w := DR) (q' := q2) rfl
    (far b :: Rest) (X.map mk ++ [C2])
  have s2 : Reaches machine (.running q2 (Tape.atL (far b :: Rest) (DR :: (X.map mk ++ [C2]))))
      (.running q1 (Tape.atR (far (!b) :: Rest) (DR :: (X.map mk ++ [C2])))) := by
    cases b
    · exact Reaches.atL_right machine (q := q2) (a := B) (w := B2) (q' := q1) rfl _ _
    · exact Reaches.atL_right machine (q := q2) (a := B2) (w := B) (q' := q1) rfl _ _
  have s3 := Reaches.atR_right machine (q := q1) (a := DR) (w := B) (q' := q1) rfl
    (far (!b) :: Rest) (X.map mk ++ [C2])
  exact s0.trans (s1.trans (s2.trans s3))

/-- A cell that another cell follows. -/
theorem blockA (j : Nat) (Mid : List (Fin 17)) (hMid : Mid.all ok2 = true)
    (Rest : List (Fin 17)) :
    Reaches machine (.running q2 (Tape.atL (replicate (j + 1) I ++ B :: I :: Rest) Mid))
      (.running q2 (Tape.atL Rest
        (IR :: BR :: replicate (j + 1) I ++ Mid.map plp ++ replicate (j + 1) I ++ [C]))) := by
  have s1 := copyN j Mid hMid (B :: I :: Rest)
  have hX : (replicate (j + 1) IR ++ Mid.map arr ++ replicate (j + 1) IR).all isArr = true :=
    all_append_of (all_append_of (all_replicate_of (by decide) _) (all_map_of hMid (by decide)))
      (all_replicate_of (by decide) _)
  have s2 := closeA _ hX Rest
  have h : (Mid.map arr).map plp = Mid.map plp := by
    rw [List.map_map]
    exact map_congr_of_all hMid (by decide)
  tape_nf [h]
  exact s1.trans s2

/-- The last cell of a family. -/
theorem blockB (j : Nat) (b : Bool) (Mid : List (Fin 17)) (hMid : Mid.all ok2 = true)
    (Rest : List (Fin 17)) :
    Reaches machine (.running q2 (Tape.atL (replicate (j + 1) I ++ B :: far b :: Rest) Mid))
      (.running q1 (Tape.atR (B :: far (!b) :: Rest)
        (replicate (j + 1) JR ++ Mid.map mk' ++ replicate (j + 1) JR ++ [C2]))) := by
  have s1 := copyN j Mid hMid (B :: far b :: Rest)
  have hX : (replicate (j + 1) IR ++ Mid.map arr ++ replicate (j + 1) IR).all isArr = true :=
    all_append_of (all_append_of (all_replicate_of (by decide) _) (all_map_of hMid (by decide)))
      (all_replicate_of (by decide) _)
  have s2 := closeB b _ hX Rest
  have h : (Mid.map arr).map mk = Mid.map mk' := by
    rw [List.map_map]
    exact map_congr_of_all hMid (by decide)
  tape_nf [h]
  exact s1.trans s2

/-- A family from one of its cells on, as the copy reads it: the numbers of
    units to copy, with `b 1` between them. -/
def seps : List Nat → List (Fin 17)
  | [] => []
  | [n] => replicate n I
  | n :: m :: ns => replicate n I ++ B :: I :: seps (m :: ns)

/-- What the copy appends to the word, still marked. -/
def appNs : List Nat → List (Fin 17)
  | [] => []
  | [n] => replicate n JR
  | n :: m :: ns => replicate n JR ++ ER :: appNs (m :: ns)

/-- Stage two for a cell and all the cells after it in its family. -/
theorem prodCopy (ns : List Nat) (hpos : ∀ n ∈ ns, 0 < n) (hne : ns ≠ []) (b : Bool)
    (Mid : List (Fin 17)) (hMid : Mid.all ok2 = true) (Rest : List (Fin 17)) :
    Reaches machine (.running q2 (Tape.atL (seps ns ++ B :: far b :: Rest) Mid))
      (.running q1 (Tape.atR (B :: far (!b) :: Rest)
        (((seps ns).map mk').reverse ++ Mid.map mk' ++ appNs ns ++ [C2]))) := by
  induction ns generalizing Mid with
  | nil => exact absurd rfl hne
  | cons n ns ih =>
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 :=
      ⟨n - 1, by have := hpos n List.mem_cons_self; omega⟩
    cases ns with
    | nil =>
      have s1 := blockB j b Mid hMid Rest
      simp only [seps, appNs] at s1 ⊢
      tape_nf []
      exact s1
    | cons m ns =>
      have s1 := blockA j Mid hMid (seps (m :: ns) ++ B :: far b :: Rest)
      have hMid' : (IR :: BR :: replicate (j + 1) I ++ Mid.map plp ++ replicate (j + 1) I ++
          [C]).all ok2 = true :=
        all_append_of (all_append_of (all_append_of
          (all_cons_of (by decide) (all_cons_of (by decide) (all_replicate_of (by decide) _)))
          (all_map_of hMid (by decide))) (all_replicate_of (by decide) _)) (by decide)
      have s2 := ih (fun n hn => hpos n (List.mem_cons_of_mem _ hn)) (by simp) _ hMid'
      have h : (Mid.map plp).map mk' = Mid.map mk' := by
        rw [List.map_map]
        exact map_congr_of_all hMid (by decide)
      simp only [seps, appNs] at s1 s2 ⊢
      tape_nf [h]
      exact s1.trans s2

/-! ## Stage three: restoring, and opening the next cycle -/

/-- Stage three. The head goes right restoring the program, the filler and
    the two addresses read, up to the `c` of the second; takes the marks off
    the rest of the word; and comes back to that `c`. -/
theorem finish (U V : List (Fin 17)) (hU : U.all isJD = true) (hV : V.all isJE = true)
    (L : List (Fin 17)) :
    Reaches machine (.running q1 (Tape.atR L (U ++ ER :: (V ++ [C2]))))
      (.running q1 (Tape.atL (U.reverse.map pl ++ L) (C2 :: (V.map pl ++ [C])))) := by
  have s1 := Reaches.sweepR machine q1 U (all_imp hU (by decide)) L (ER :: (V ++ [C2]))
  have s2 := Reaches.atR_right machine (q := q1) (a := ER) (w := EL) (q' := q2) rfl
    (U.reverse.map (machine.write q1) ++ L) (V ++ [C2])
  have s3 := Reaches.sweepR machine q2 V (all_imp hV (by decide))
    (EL :: (U.reverse.map (machine.write q1) ++ L)) [C2]
  have s4 := Reaches.atR_left machine (q := q2) (a := C2) (w := C) (q' := q2) rfl
    (V.reverse.map (machine.write q2) ++ EL :: (U.reverse.map (machine.write q1) ++ L)) []
  have hxs : (V.reverse.map (machine.write q2)).all (machine.loops .L q2) = true :=
    all_map_of (all_reverse_of hV) (by decide)
  have s5 := Reaches.sweepL machine q2 (V.reverse.map (machine.write q2)) hxs
    (EL :: (U.reverse.map (machine.write q1) ++ L)) [C]
  have s6 := Reaches.atL_left machine (q := q2) (a := EL) (w := C2) (q' := q1) rfl
    (U.reverse.map (machine.write q1) ++ L)
    ((V.reverse.map (machine.write q2)).reverse.map (machine.write q2) ++ [C])
  have hU' : U.map (machine.write q1) = U.map pl := map_congr_of_all hU (by decide)
  have hV' : (V.map (machine.write q2)).map (machine.write q2) = V.map pl := by
    rw [List.map_map]
    exact map_congr_of_all hV (by decide)
  tape_nf [hU', hV']
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))

/-- The first count of the next cycle, without the step that starts it: the
    restored filler and addresses become filler again, and the first `b` of
    the program is marked. -/
theorem reopen (n : Nat) (Rest R : List (Fin 17)) :
    Reaches machine (.running q1 (Tape.atL (replicate n I ++ B :: Rest) (C2 :: R)))
      (.running q1 (Tape.atR (IL :: (replicate n IL ++ BL :: Rest)) R)) := by
  have s1 := Reaches.sweepL machine q1 (replicate n I) (all_replicate_of (by decide) n)
    (B :: Rest) (C2 :: R)
  have s2 := Reaches.atL_right machine (q := q1) (a := B) (w := BL) (q' := q1) rfl Rest
    ((replicate n I).reverse.map (machine.write q1) ++ C2 :: R)
  have hys : ((replicate n I).reverse.map (machine.write q1) ++ [C2]).all
      (machine.loops .R q1) = true :=
    all_append_of (all_map_of (all_reverse_of
      (all_replicate_of (p := fun a => a == I) (by decide) n)) (by decide)) (by decide)
  have s3 := Reaches.sweepR machine q1 ((replicate n I).reverse.map (machine.write q1) ++ [C2])
    hys (BL :: Rest) R
  tape_nf []
  exact s1.trans (s2.trans s3)

/-! ## The program on the tape -/

theorem far_eq (b : Bool) : (if b = true then B2 else B) = far b := by cases b <;> rfl

theorem famCells_eq (f : List Nat) : famCells f = blocks (f.map (· + 1)) := by
  induction f with
  | nil => rfl
  | cons c f ih => simp only [famCells, blocks] at ih ⊢; simp [ih]

theorem famCells_append (f g : List Nat) : famCells (f ++ g) = famCells f ++ famCells g := by
  simp [famCells]

theorem seps_succ (d : Nat) (t : List Nat) : seps ((d + 1) :: t) = I :: seps (d :: t) := by
  cases t <;> simp [seps, List.replicate_succ]

/-- A family from one cell on, with the first unit count one more than the
    cell: the cells and the near `b` of the terminator. -/
theorem famCells_cons_eq (c : Nat) (t : List Nat) :
    famCells (c :: t) = seps ((c + 1) :: t) ++ [B] := by
  induction t generalizing c with
  | nil => simp [famCells, seps]
  | cons d t ih =>
    have h1 : famCells (c :: d :: t) = replicate (c + 1) I ++ B :: famCells (d :: t) := by
      simp [famCells]
    rw [h1, ih d, seps_succ d t]
    simp [seps]

theorem fam_split (f : List Nat) (i : Nat) (h : i < f.length) :
    famCells f = blocks ((f.take i).map (· + 1)) ++
      (seps ((f.getD i 0 + 1) :: f.drop (i + 1)) ++ [B]) := by
  have h1 : f = f.take i ++ (f[i] :: f.drop (i + 1)) := by
    rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
  have h2 : f.getD i 0 = f[i] := by simp [List.getD_eq_getElem?_getD, h]
  rw [h2]
  conv => lhs; rw [h1]
  rw [famCells_append, famCells_eq, famCells_cons_eq]

theorem toggle_length (σ : List Bool) (k : Nat) : (toggle σ k).length = σ.length := by
  induction σ generalizing k with
  | nil => rfl
  | cons b σ ih => cases k <;> simp [toggle, ih]

/-- The tape of a program at a cell that may be read: the blocks the count
    passes, the cells the copy reads, the terminator, and the rest. Reading
    the cell changes the state of the far cell of the terminator only. -/
theorem layout_split (P : Prog) : ∀ (σ : List Bool) (u k i : Nat), σ.length = P.length →
    locate P u = some (k, i) → (σ.take k).all (· == false) = true →
    ∃ (as : List Nat) (b : Bool) (Rest : List (Fin 17)), as.length = u ∧
      layout P σ = blocks as ++ (seps (cellOut P k i) ++ B :: far b :: Rest) ∧
      layout P (toggle σ k) = blocks as ++ (seps (cellOut P k i) ++ B :: far (!b) :: Rest) := by
  induction P with
  | nil => intro σ u k i _ h; simp [locate] at h
  | cons f P ih =>
    intro σ u k i hl h hf
    cases σ with
    | nil => exact absurd hl.symm (Nat.succ_ne_zero _)
    | cons s0 σ =>
      have hl' : σ.length = P.length := by simpa using hl
      by_cases h1 : u < f.length
      · rw [locate_cons_lt f P u h1] at h
        obtain ⟨rfl, rfl⟩ : 0 = k ∧ u = i := by simpa using h
        refine ⟨(f.take u).map (· + 1), s0, layout P σ, by simp; omega, ?_, ?_⟩
        · show famCells f ++ (if s0 = true then B2 else B) :: layout P σ = _
          rw [fam_split f u h1, far_eq]
          simp [cellOut]
        · show famCells f ++ (if (!s0) = true then B2 else B) :: layout P σ = _
          rw [fam_split f u h1, far_eq]
          simp [cellOut]
      · by_cases h2 : u = f.length
        · simp [locate, h2] at h
        · obtain ⟨u', rfl⟩ : ∃ u', u = f.length + 1 + u' := ⟨u - f.length - 1, by omega⟩
          rw [locate_cons_ge] at h
          cases hloc : locate P u' with
          | none => simp [hloc] at h
          | some p =>
            obtain ⟨k', i'⟩ := p
            rw [hloc] at h
            obtain ⟨rfl, rfl⟩ : k' + 1 = k ∧ i' = i := by simpa using h
            have hf2 : (s0 == false) = true ∧ (σ.take k').all (· == false) = true := by
              simpa only [List.take_succ_cons, List.all_cons, Bool.and_eq_true] using hf
            have hs0 : s0 = false := by simpa using hf2.1
            subst hs0
            obtain ⟨as, b, Rest, hlen, e1, e2⟩ := ih σ u' k' i' hl' hloc hf2.2
            refine ⟨f.map (· + 1) ++ 0 :: as, b, Rest, by simp [hlen]; omega, ?_, ?_⟩
            · show famCells f ++ B :: layout P σ = _
              rw [e1, famCells_eq, blocks_append, blocks_cons]
              simp [cellOut]
            · show famCells f ++ B :: layout P (toggle σ k') = _
              rw [e2, famCells_eq, blocks_append, blocks_cons]
              simp [cellOut]

/-! ## One cycle -/

/-- Left arrows off `1` and `b`. -/
def unL (a : Fin 17) : Fin 17 := if a = IL then I else if a = BL then B else a

theorem unL_IL : unL IL = I := rfl
theorem unL_BL : unL BL = B := rfl

theorem all_seps (ns : List Nat) : (seps ns).all isIB = true := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    cases ns with
    | nil => exact all_replicate_of (by decide) n
    | cons m ns =>
      show (replicate n I ++ B :: I :: seps (m :: ns)).all isIB = true
      exact all_append_of (all_replicate_of (by decide) n)
        (all_cons_of (by decide) (all_cons_of (by decide) ih))

theorem encNat_cons (u : Nat) (w : List Nat) :
    encNat (u :: w) = replicate u I ++ C :: encNat w := by
  simp [encNat]

theorem encNat_append (w w' : List Nat) : encNat (w ++ w') = encNat w ++ encNat w' := by
  simp [encNat]

theorem all_encNat (w : List Nat) : (encNat w).all isIC = true := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    rw [encNat_cons]
    exact all_append_of (all_replicate_of (by decide) u) (all_cons_of (by decide) ih)

theorem all_appNs (ns : List Nat) : (appNs ns).all isJE = true := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    cases ns with
    | nil => exact all_replicate_of (by decide) n
    | cons m ns =>
      show (replicate n JR ++ ER :: appNs (m :: ns)).all isJE = true
      exact all_append_of (all_replicate_of (by decide) n) (all_cons_of (by decide) ih)

/-- With the marks off and a closing `c`, what the copy appended is the code
    of the output. -/
theorem appNs_pl (ns : List Nat) (hne : ns ≠ []) : (appNs ns).map pl ++ [C] = encNat ns := by
  induction ns with
  | nil => exact absurd rfl hne
  | cons n ns ih =>
    cases ns with
    | nil => simp [appNs, encNat, pl_JR]
    | cons m ns =>
      have := ih (by simp)
      rw [encNat_cons, ← this]
      simp [appNs, pl_JR, pl_ER]

/-- From the end of the count to the end of stage three. -/
theorem cycleMid (F : List (Fin 17)) (hF : F.all isLB = true) (ns : List Nat)
    (hpos : ∀ n ∈ ns, 0 < n) (hne : ns ≠ []) (b : Bool) (v : Nat) (E : List (Fin 17))
    (hE : E.all isIC = true) (Rest : List (Fin 17)) :
    Reaches machine
      (.running q1 (Tape.atR (F ++ (seps ns ++ B :: far b :: Rest))
        (C :: (replicate v I ++ C :: E))))
      (.running q1 (Tape.atL
        (replicate v I ++ I :: (F.map unL ++ (seps ns ++ B :: far (!b) :: Rest)))
        (C2 :: (E ++ encNat ns)))) := by
  have s1 := toCopy F hF (seps ns ++ B :: far b :: Rest) (replicate v I ++ C :: E)
  have hW : (F.map (machine.write q2)).all (fun a => a == IR || a == BR) = true :=
    all_map_of hF (by decide)
  have hMid : ((F.map (machine.write q2)).reverse ++ IR :: (replicate v I ++ C :: E)).all ok2
      = true :=
    all_append_of (all_reverse_of (all_imp hW (by decide)))
      (all_cons_of (by decide) (all_append_of (all_replicate_of (by decide) v)
        (all_cons_of (by decide) (all_imp hE (by decide)))))
  have s2 := prodCopy ns hpos hne b _ hMid Rest
  have hU : (((seps ns).map mk').reverse ++ (((F.map (machine.write q2)).reverse).map mk' ++
      JR :: replicate v JR)).all isJD = true :=
    all_append_of (all_reverse_of (all_map_of (all_seps ns) (by decide)))
      (all_append_of (all_map_of (all_reverse_of hW) (by decide))
        (all_cons_of (by decide) (all_replicate_of (by decide) v)))
  have hV : (E.map mk' ++ appNs ns).all isJE = true :=
    all_append_of (all_map_of hE (by decide)) (all_appNs ns)
  have s3 := finish _ _ hU hV (B :: far (!b) :: Rest)
  have h1 : ((F.map (machine.write q2)).map mk').map pl = F.map unL := by
    rw [List.map_map, List.map_map]
    exact map_congr_of_all hF (by decide)
  have h2 : ((seps ns).map mk').map pl = seps ns := by
    rw [List.map_map]
    exact map_eq_self_of_all (all_seps ns) (by decide)
  have h3 : (E.map mk').map pl = E := by
    rw [List.map_map]
    exact map_eq_self_of_all hE (by decide)
  have h4 := appNs_pl ns hne
  tape_nf [h1, h2, h3, h4]
  exact s1.trans (s2.trans s3)

theorem rep3 (a : Fin 17) (v u z : Nat) (X : List (Fin 17)) :
    replicate (v + 1 + u + z) a ++ X
      = replicate v a ++ a :: (replicate u a ++ (replicate z a ++ X)) := by
  rw [← List.replicate_append_replicate, ← List.replicate_append_replicate,
    ← List.replicate_append_replicate]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.replicate_one]

/-- One step of the program is one cycle of the machine, when the step is
    legal. -/
theorem cycle (P : Prog) (z u v : Nat) (rest : List Nat) (σ : List Bool) (k i : Nat)
    (hl : σ.length = P.length) (hloc : locate P u = some (k, i))
    (hf : (σ.take k).all (· == false) = true)
    (ht : ((P.getD k []).drop (i + 1)).all (1 ≤ ·) = true) :
    Reaches machine (startCfg P z ⟨u :: v :: rest, σ⟩)
      (startCfg P (z + u + v + 2) ⟨rest ++ cellOut P k i, toggle σ k⟩) := by
  obtain ⟨as, b, Rest, hlen, e1, e2⟩ := layout_split P σ u k i hl hloc hf
  have hpos : ∀ n ∈ cellOut P k i, 0 < n := by
    intro n hn
    rw [cellOut, List.mem_cons] at hn
    rcases hn with rfl | hn
    · omega
    · have h1 := List.all_eq_true.mp ht n hn
      have h2 : 1 ≤ n := by simpa using h1
      omega
  have hne : cellOut P k i ≠ [] := by simp [cellOut]
  subst hlen
  have hF0 : (replicate z IL ++ [BL]).all isLB = true :=
    all_append_of (all_replicate_of (by decide) z) (by decide)
  have s1 := stage1 as (replicate z IL ++ [BL]) hF0
    (seps (cellOut P k i) ++ B :: far b :: Rest) (C :: (replicate v I ++ C :: encNat rest))
  have hF : (replicate as.length IL ++ (replicate z IL ++ [BL]) ++ (blocks as).map toL).all isLB
      = true :=
    all_append_of (all_append_of (all_replicate_of (by decide) _) hF0)
      (all_map_of (all_blocks as) (by decide))
  have s2 := cycleMid _ hF (cellOut P k i) hpos hne b v (encNat rest) (all_encNat rest) Rest
  have s3 := reopen (v + 1 + as.length + z)
    (blocks as ++ (seps (cellOut P k i) ++ B :: far (!b) :: Rest))
    (encNat rest ++ encNat (cellOut P k i))
  rw [rep3 I v as.length z] at s3
  have hA : ((blocks as).map toL).map unL = blocks as := by
    rw [List.map_map]
    exact map_eq_self_of_all (all_blocks as) (by decide)
  have hz : z + as.length + v + 2 = (v + 1 + as.length + z) + 1 := by omega
  simp only [startCfg, e1, e2, encNat_cons, encNat_append, hz, List.replicate_succ]
  tape_nf [unL_IL, unL_BL, hA]
  exact s1.trans (s2.trans s3)

/-! ## Halting -/

/-- The whole tape of a program whose families below the top are fresh: all
    of it blocks up to the wall, or up to the stale far cell of the top
    terminator. -/
theorem layout_all (P : Prog) : ∀ σ : List Bool, σ.length = P.length →
    (σ.take (P.length - 1)).all (· == false) = true →
    ∃ as : List Nat, (layout P σ = blocks as ++ [EL, EL] ∧ as.length = size P) ∨
      (layout P σ = blocks as ++ B2 :: [EL, EL] ∧ as.length + 1 = size P) := by
  induction P with
  | nil => intro σ _ _; exact ⟨[], Or.inl ⟨rfl, rfl⟩⟩
  | cons f P ih =>
    intro σ hl hf
    cases σ with
    | nil => exact absurd hl.symm (Nat.succ_ne_zero _)
    | cons s0 σ =>
      have hl' : σ.length = P.length := by simpa using hl
      cases P with
      | nil =>
        have hσ : σ = [] := List.eq_nil_of_length_eq_zero hl'
        subst hσ
        cases s0 with
        | false =>
          refine ⟨f.map (· + 1) ++ [0], Or.inl ⟨?_, by simp [size]⟩⟩
          show famCells f ++ B :: [EL, EL] = _
          rw [famCells_eq, blocks_append]
          simp [blocks]
        | true =>
          refine ⟨f.map (· + 1), Or.inr ⟨?_, by simp [size]⟩⟩
          show famCells f ++ B2 :: [EL, EL] = _
          rw [famCells_eq]
      | cons f' P =>
        have e1 : (f :: f' :: P).length - 1 = ((f' :: P).length - 1) + 1 := by simp
        rw [e1, List.take_succ_cons, List.all_cons, Bool.and_eq_true] at hf
        have hs0 : s0 = false := by simpa using hf.1
        subst hs0
        obtain ⟨as, h⟩ := ih σ hl' hf.2
        refine ⟨f.map (· + 1) ++ 0 :: as, ?_⟩
        rcases h with ⟨e, hlen⟩ | ⟨e, hlen⟩
        · refine Or.inl ⟨?_, by rw [size_cons, ← hlen]; simp; omega⟩
          show famCells f ++ B :: layout (f' :: P) σ = _
          rw [e, famCells_eq, blocks_append, blocks_cons]
          simp
        · refine Or.inr ⟨?_, by rw [size_cons, ← hlen]; simp; omega⟩
          show famCells f ++ B :: layout (f' :: P) σ = _
          rw [e, famCells_eq, blocks_append, blocks_cons]
          simp

theorem halt_at (L R : List (Fin 17)) {c : Config 2 17}
    (h : Reaches machine c (.running q1 (Tape.atL (EL :: L) R))) : Halts machine c :=
  (h.trans (Reaches.of_step rfl)).halts (step_atL_halt machine (q := q1) (a := EL) rfl L R)

/-- The count runs to the wall, or stops exactly at it. -/
theorem haltA (as : List Nat) (z d : Nat) (R : List (Fin 17)) :
    Halts machine (.running q1 (Tape.atR ((replicate z IL ++ [BL]) ++ blocks as ++ [EL, EL])
      (replicate as.length I ++ (replicate d I ++ C :: R)))) := by
  have hF0 : (replicate z IL ++ [BL]).all isLB = true :=
    all_append_of (all_replicate_of (by decide) z) (by decide)
  have s1 := stage1 as (replicate z IL ++ [BL]) hF0 [EL, EL] (replicate d I ++ C :: R)
  have hF : (replicate as.length IL ++ (replicate z IL ++ [BL]) ++ (blocks as).map toL).all isLB
      = true :=
    all_append_of (all_append_of (all_replicate_of (by decide) _) hF0)
      (all_map_of (all_blocks as) (by decide))
  cases d with
  | zero =>
    have s2 := toCopy _ hF [EL, EL] R
    have s3 := Reaches.atL_left machine (q := q2) (a := EL) (w := C2) (q' := q1) rfl [EL]
      (((replicate as.length IL ++ (replicate z IL ++ [BL]) ++ (blocks as).map toL).map
        (machine.write q2)).reverse ++ IR :: R)
    exact halt_at [] _ (s1.trans (s2.trans s3))
  | succ d =>
    have s2 := Reaches.atR_left machine (q := q1) (a := I) (w := C2) (q' := q1) rfl
      (replicate as.length IL ++ (replicate z IL ++ [BL]) ++ (blocks as).map toL ++ [EL, EL])
      (replicate d I ++ C :: R)
    have s3 := Reaches.sweepL machine q1 _ (all_imp hF (by decide)) [EL, EL]
      (C2 :: (replicate d I ++ C :: R))
    exact halt_at [EL] _ (s1.trans (s2.trans s3))

/-- The count meets the stale far cell of the top terminator. -/
theorem haltB (as : List Nat) (z d : Nat) (R : List (Fin 17)) :
    Halts machine (.running q1 (Tape.atR
      ((replicate z IL ++ [BL]) ++ blocks as ++ B2 :: [EL, EL])
      (replicate as.length I ++ (replicate (d + 1) I ++ C :: R)))) := by
  have hF0 : (replicate z IL ++ [BL]).all isLB = true :=
    all_append_of (all_replicate_of (by decide) z) (by decide)
  have s1 := stage1 as (replicate z IL ++ [BL]) hF0 (B2 :: [EL, EL])
    (replicate (d + 1) I ++ C :: R)
  have hF : (replicate as.length IL ++ (replicate z IL ++ [BL]) ++ (blocks as).map toL).all isLB
      = true :=
    all_append_of (all_append_of (all_replicate_of (by decide) _) hF0)
      (all_map_of (all_blocks as) (by decide))
  have s2 := Reaches.atR_left machine (q := q1) (a := I) (w := C2) (q' := q1) rfl
    (replicate as.length IL ++ (replicate z IL ++ [BL]) ++ (blocks as).map toL ++ B2 :: [EL, EL])
    (replicate d I ++ C :: R)
  have s3 := Reaches.sweepL machine q1 _ (all_imp hF (by decide)) (B2 :: [EL, EL])
    (C2 :: (replicate d I ++ C :: R))
  have s4 := Reaches.atL_left machine (q := q1) (a := B2) (w := DR) (q' := q2) rfl [EL, EL]
    ((replicate as.length IL ++ (replicate z IL ++ [BL]) ++ (blocks as).map toL).reverse.map
      (machine.write q1) ++ C2 :: (replicate d I ++ C :: R))
  have s5 := Reaches.atL_left machine (q := q2) (a := EL) (w := C2) (q' := q1) rfl [EL]
    (DR :: ((replicate as.length IL ++ (replicate z IL ++ [BL]) ++ (blocks as).map toL).reverse.map
      (machine.write q1) ++ C2 :: (replicate d I ++ C :: R)))
  exact halt_at [] _ (s1.trans (s2.trans (s3.trans (s4.trans s5))))

theorem startCfg_split (P : Prog) (z d v : Nat) (as rest : List Nat) (σ : List Bool)
    (T : List (Fin 17)) (e : layout P σ = blocks as ++ T) :
    startCfg P z ⟨(as.length + d) :: v :: rest, σ⟩ =
      .running q1 (Tape.atR ((replicate z IL ++ [BL]) ++ blocks as ++ T)
        (replicate as.length I ++ (replicate d I ++ C :: encNat (v :: rest)))) := by
  simp only [startCfg, e, encNat_cons, List.append_assoc, List.cons_append, List.nil_append]
  rw [← List.replicate_append_replicate, List.append_assoc]

/-- On a halting address the machine halts. -/
theorem halting (P : Prog) (z u v : Nat) (rest : List Nat) (σ : List Bool)
    (hl : σ.length = P.length) (hu : size P ≤ u)
    (hf : (σ.take (P.length - 1)).all (· == false) = true) :
    Halts machine (startCfg P z ⟨u :: v :: rest, σ⟩) := by
  obtain ⟨as, h⟩ := layout_all P σ hl hf
  rcases h with ⟨e, hlen⟩ | ⟨e, hlen⟩
  · obtain ⟨d, rfl⟩ : ∃ d, u = as.length + d := ⟨u - as.length, by omega⟩
    rw [startCfg_split P z d v as rest σ _ e]
    exact haltA as z d _
  · obtain ⟨d, rfl⟩ : ∃ d, u = as.length + (d + 1) := ⟨u - as.length - 1, by omega⟩
    rw [startCfg_split P z (d + 1) v as rest σ _ e]
    exact haltB as z d _

/-! ## The machine follows the program -/

theorem layout_nil (P : Prog) : layout P [] = layout P (replicate P.length false) := by
  induction P with
  | nil => rfl
  | cons f P ih => simp [layout, List.replicate_succ, ih]

theorem startCfg_ne (P : Prog) (z d : Nat) (s s' : PState) :
    startCfg P z s ≠ startCfg P (z + d + 1) s' := by
  intro h
  have h1 : replicate z IL ++ BL :: layout P s.stale
      = replicate (z + d + 1) IL ++ BL :: layout P s'.stale := by
    simp only [startCfg, Config.running.injEq, true_and] at h
    exact congrArg Tape.left h
  have h2 : (replicate z IL ++ BL :: layout P s.stale)[z]? = some BL := by
    rw [List.getElem?_append_right (by simp)]
    simp
  have h3 : (replicate (z + d + 1) IL ++ BL :: layout P s'.stale)[z]? = some IL := by
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, if_pos (by omega)]
  rw [h1, h3] at h2
  exact absurd h2 (by decide)

/-- The machine halts on the tape of a program exactly when the program
    halts, on every run all of whose steps are legal. -/
theorem machineSpec : MachineSpec := by
  intro P w hL
  show Halts machine (.running q1 (encodeTape P w)) ↔ _
  have h0 : (Config.running q1 (encodeTape P w) : Config 2 17) = startCfg P 0 (P.init w) := by
    simp [startCfg, encodeTape, Prog.init, layout_nil]
  rw [h0, halts_iff_iter]
  unfold Prog.Halts
  refine halts_iff_of_simulation P.step (step machine) P.isHalted Config.isHalted
    (fun s c => s.stale.length = P.length ∧ P.Legal s ∧ ∃ z, c = startCfg P z s)
    (isHalted_step machine) ?_ ?_ ?_ ⟨by simp [Prog.init], hL, 0, rfl⟩
  · rintro s c ⟨hl, hleg, z, rfl⟩ hs
    rw [← halts_iff_iter]
    have h1 : P.legalAt s = true := hleg 0
    obtain ⟨word, σ⟩ := s
    cases word with
    | nil => simp [Prog.legalAt] at h1
    | cons u t =>
      cases t with
      | nil => simp [Prog.legalAt] at h1
      | cons v rest =>
        cases hloc : locate P u with
        | some p => simp [Prog.isHalted, hloc] at hs
        | none =>
          simp only [Prog.legalAt, hloc, Bool.and_eq_true, decide_eq_true_eq] at h1
          exact halting P z u v rest σ hl h1.1 h1.2
  · rintro s c ⟨_, _, z, rfl⟩ hc
    exact absurd hc (by simp [startCfg, Config.isHalted])
  · rintro s c ⟨hl, hleg, z, rfl⟩ hs
    have h1 : P.legalAt s = true := hleg 0
    have hleg' : P.Legal (P.step s) := fun n => hleg (n + 1)
    obtain ⟨word, σ⟩ := s
    cases word with
    | nil => simp [Prog.legalAt] at h1
    | cons u t =>
      cases t with
      | nil => simp [Prog.legalAt] at h1
      | cons v rest =>
        cases hloc : locate P u with
        | none => simp [Prog.isHalted, hloc] at hs
        | some p =>
          obtain ⟨k, i⟩ := p
          simp only [Prog.legalAt, hloc, Bool.and_eq_true] at h1
          have hstep : P.step ⟨u :: v :: rest, σ⟩ = ⟨rest ++ cellOut P k i, toggle σ k⟩ := by
            simp [Prog.step, hloc]
          have hc := cycle P z u v rest σ k i hl hloc h1.1 h1.2
          have hz : z + u + v + 2 = z + (u + v + 1) + 1 := by omega
          obtain ⟨j, hj, hit⟩ := hc.iter_pos_of_ne (by rw [hz]; exact startCfg_ne P z _ _ _)
          rw [hstep] at hleg' ⊢
          exact ⟨j, hj, by simpa [toggle_length] using hl, hleg', z + u + v + 2, hit⟩

end M2N17

end Utmost
