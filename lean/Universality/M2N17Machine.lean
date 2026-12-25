import Universality.M2N17

/-!
# `MachineSpec` for the `(2,17)` candidate: work in progress

The machine against the model of family programs, stage by stage. The plan is
in `universality/2x17.md`, section 5.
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

end M2N17

end Utmost
