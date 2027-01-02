import Decidability.M4N2.Gliders.T19M7.Readers.TriSerial

/-!
# Chaining an arbitrary number of internal reader passes

A successful pass keeps the common header and returns a new suffix.
Its output may itself contain a program to run on the next pass.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Emit

open Utmost Control Row Serial

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {p q w x y z u v t : Word} {n m : Nat} {b : Bool}

structure Full (p w y : Word) : Prop where
  act : Acts p w y
  length : y.length = w.length + (Formula.stream p).length

theorem Full.join (h : Full p x y) (a : Full q y z) : Full (p ++ q) x z := by
  refine ⟨h.act.append a.act,?_⟩
  rw [a.length,h.length,Formula.stream_append,List.length_append,Nat.add_assoc]

theorem prefix_size (n : Nat) (h : runPrefix n p w = some y) :
    y.length = w.length + (Formula.stream p).length := by
  induction p generalizing w with
  | nil => cases h; rfl
  | cons c p ih =>
    rcases bit c with rfl | rfl
    · change (prefixJ n w).bind (runPrefix n p) = some y at h
      cases g : prefixJ n w with
      | none => rw [g] at h; contradiction
      | some x =>
        rw [g] at h
        have u := Space.prefix_cost n g
        rw [ih (w := x) h]
        change x.length + _ = w.length + ((Formula.stream p).length+1+1)
        omega
    · rw [ih (w := I :: w) h,List.length_cons]
      change _ = w.length + ((Formula.stream p).length+1)
      omega

theorem local_run (n : Nat) (h : runPrefix n p x = some y) (w : Word) :
    Full p (x ++ w) (y ++ w) := by
  refine ⟨run_ok h w,?_⟩
  rw [List.length_append,List.length_append,prefix_size n h]
  omega

def Heads (p x y : Word) := ∃ z, Full p x (y ++ z)
def check (p x y : Word) := Balance.passes p x y

theorem checked (h : check p x y = true) (w : Word) : Heads p (x ++ w) y := by
  unfold check Balance.passes at h
  cases a : runPrefix 120 p x with
  | none => rw [a] at h; contradiction
  | some z =>
    rw [a] at h
    refine ⟨z.drop y.length ++ w,?_⟩
    rw [← List.append_assoc]
    exact local_run 120 (a.trans (congrArg some (of_decide_eq_true h))) _

def Reply (w y : Word) := Full [O] w (header ++ y)

theorem Reply.size (h : Reply w y) : y.length + 16 = w.length := by
  have t := h.length
  rw [List.length_append,show header.length = 18 by rfl,
    show (Formula.stream [O]).length = 2 by rfl] at t
  omega

theorem Reply.test (h : Reply w y) : Space.probe w 0 = some (header ++ y) :=
  measured h.act h.length

theorem Reply.keep (h : Reply w y) (p : Row) : Reply (records p ++ w) (records p ++ y) := by
  induction p with
  | nil => exact h
  | cons i p ih =>
    rw [records_cons,List.append_assoc,List.append_assoc]
    refine ⟨Replay.peel_ok 100 (readRecord i) (ih.act.append (store i _)),?_⟩
    have := ih.size
    simp only [List.length_append,show header.length = 18 by rfl,
      show (Formula.stream [O]).length = 2 by rfl] at *
    omega

/-- Only sources with an exact answer and sources with no ordinary J answer occur. -/
inductive Verdict (w : Word) : Bool → Prop
  | yes {y : Word} : Reply w y → Verdict w true
  | no : (∀ y, ¬ Acts [O] w y) → Verdict w false

theorem one_iff (w y : Word) : Acts [O] w y ↔ J w (some y) := by
  constructor
  · intro a
    cases a with | call t u => cases u; exact t
  · intro h; exact .call h (.nil _)

theorem Verdict.failed (a : Verdict w false) : ¬ Live.Success w := by
  cases a with
  | no h =>
    rintro ⟨x,g⟩
    exact h x ((one_iff _ _).mpr g)

theorem Verdict.physical (a : Verdict w b) :
    (HaltsFrom Live.T19Machine 0 ⟨[O,I,I,I],I,chunk 0 w⟩ ↔ b = true) ∧
    (HaltsFrom Sister.M 0 (Sister.input w) ↔ b = true) := by
  cases b with
  | true =>
    cases a with
    | yes e =>
      exact ⟨iff_of_true (t19 e.test) rfl,iff_of_true (m7 e.test).2.2 rfl⟩
  | false =>
    have u := a.failed
    have g : Space.probe w 0 = none := by
      cases t : Space.probe w 0 with
      | none => rfl
      | some y =>
        obtain ⟨x,_,e,_⟩ := (Space.calibrated _ _ _).mp t
        exact (u ⟨_,e⟩).elim
    constructor
    · exact iff_of_false (fun h => u ((Live.two w).mpr (.inr h))) (by decide)
    · rw [Sister.physical]
      refine iff_of_false ?_ (by decide)
      intro h
      exact Sister.escape g (Sister.complete h)

/-- Equal even in the presence of arbitrary extra fuel. -/
structure Same (w y : Word) : Prop where
  length : w.length = y.length
  act : ∀ z, Acts [O] w z ↔ Acts [O] y z

theorem Same.apply (h : Same w y) (a : Verdict y b) : Verdict w b := by
  cases a with
  | no u => exact .no fun z t => u _ ((h.act z).mp t)
  | yes u =>
    exact .yes ⟨(h.act _).mpr u.act,by rw [h.length,u.length]⟩

theorem Same.trans (h : Same w x) (t : Same x y) : Same w y :=
  ⟨h.length.trans t.length,fun z => (h.act z).trans (t.act z)⟩

theorem Same.refl (w : Word) : Same w w := ⟨rfl,fun _ => Iff.rfl⟩

theorem replace_V (u : ∀ z, Acts [O] w z → Acts [O] y z)
    (t : Acts [O] (V ++ w) x) : Acts [O] (V ++ y) x := by
  have a := peel_back 100 openV t
  cases a with
  | call j rest =>
    exact Replay.peel_ok 100 openV (.call ((one_iff _ _).mp (u _ (.call j (.nil _)))) rest)

theorem Same.fueled (h : Same w y) (n : Nat) : Same (fuel n ++ w) (fuel n ++ y) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [fuel,copies,List.append_assoc,List.append_assoc]
    exact ⟨by simp only [List.length_append,h.length],
      fun _ => ⟨replace_V (fun z => (ih.act z).mp),replace_V (fun z => (ih.act z).mpr)⟩⟩

theorem Reply.consume (h : Reply w y) :
    Same (V ++ w) (record 2 ++ (record 2 ++ y)) := by
  refine ⟨?_,fun z => ⟨?_,renew h.act⟩⟩
  · have := h.size
    simp only [List.length_append,show V.length = 24 by rfl,show (record 2).length = 20 by rfl]
    omega
  · intro a
    have d := peel_back 100 openV a
    cases d with
    | call j k =>
      cases Space.unique j ((one_iff _ _).mp h.act)
      rw [← List.append_assoc]
      exact Replay.peel_ok 200 openG (peel_back 200 openK k)

theorem Reply.step (h : Reply w y) (n : Nat) :
    Same (fuel (n+1) ++ w) (fuel n ++ (record 2 ++ (record 2 ++ y))) := by
  rw [fuel,shift,List.append_assoc]
  exact h.consume.fueled _

theorem Verdict.no_fueled (h : Verdict w false) (n : Nat) :
    Verdict (fuel n ++ w) false := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [fuel,copies,List.append_assoc]
    apply Verdict.no
    intro z t
    have a := peel_back 100 openV t
    cases a with | call j _ => exact ih.failed ⟨_,j⟩

/-- The order on the tape is the reverse of the order of consumption. -/
inductive Reads : Row → Word → Word → Prop where
  | nil (x : Word) : Reads [] x x
  | cons {r : Fin 3} {rs : Row} {w x y : Word} : Reads rs w x →
      Reply (record r ++ x) y → Reads (r::rs) w y

variable {rs ss : Row}

theorem Reads.cat (g : Reads rs w x) (h : Reads ss x y) : Reads (ss ++ rs) w y := by
  induction h with
  | nil => exact g
  | cons _ e ih => exact .cons (ih g) e

theorem pad_add (n m : Nat) : zeros (n+m) = zeros n ++ zeros m := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add,zeros,copies,zeros] at *
    rw [ih,copies,List.append_assoc]

theorem Reply.pref (t : Reply w y) (n : Nat) : Reply (zeros n ++ w) (zeros n ++ y) := by
  refine ⟨keep_zeros _ t.act,?_⟩
  have l := t.size
  simp only [List.length_append,show header.length = 18 by rfl,
    show (Formula.stream [O]).length = 2 by rfl] at l ⊢
  omega

theorem Reads.drain (g : Reads rs w y) (p : Row) (n : Nat) :
    Same (fuel (n+rs.length) ++ (records (p ++ rs) ++ w))
      (fuel n ++ (zeros (2*rs.length) ++ (records p ++ y))) := by
  induction g generalizing p n with
  | nil => rw [List.append_nil]; exact Same.refl _
  | @cons r rs w x y _ a ih =>
    have u := ih (p ++ [r]) (n+1)
    rw [List.append_assoc p,List.singleton_append,
      show records (p ++ [r]) = records p ++ record r by
        simp only [records,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil],
      List.append_assoc (records p)] at u
    rw [List.length_cons,show n + (rs.length+1) = n+1+rs.length by omega]
    apply u.trans
    have h := (a.keep p).pref (2*rs.length)
    rw [show 2*(rs.length+1) = 2+2*rs.length by omega,pad_add,List.append_assoc (zeros 2)]
    exact h.step n

theorem Reads.early (g : Reads rs w y) (p : Row) (hn : n < rs.length) :
    Verdict (fuel n ++ (records (p ++ rs) ++ w)) true := by
  induction g generalizing p with
  | nil => exact False.elim (Nat.not_lt_zero _ hn)
  | @cons r rs w x y g a ih =>
    rw [List.length_cons] at hn
    have eq : p ++ r :: rs = p ++ [r] ++ rs := by rw [List.append_assoc]; rfl
    rw [eq]
    by_cases small : n < rs.length
    · exact ih _ small
    rw [show n = 0+rs.length by omega]
    apply (g.drain _ _).apply
    rw [show records (p ++ [r]) = records p ++ record r by
        simp only [records,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil],
      List.append_assoc (records p)]
    exact .yes ((a.keep p).pref _)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Emit
