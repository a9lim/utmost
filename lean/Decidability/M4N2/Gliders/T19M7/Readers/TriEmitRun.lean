import Decidability.M4N2.Gliders.T19M7.Readers.TriEmit

/-!
# Halting on every input to the serial emitting reader
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Emit

open Utmost Control Row Serial

set_option maxRecDepth 24000
set_option maxHeartbeats 5600000

variable {p w x y z : Word} {n : Nat} {b : Bool}

def spent : Fin 4 → Nat
  | 0 | 2 => 1
  | 1 | 3 => 2

def later : Fin 4 → Fin 4
  | 0 => 1
  | 1 | 3 => 2
  | 2 => 3

theorem over : ∀ i, check [O] (zeros (spent i) ++ post i) (header ++ post (later i)) = true := by
  decide +kernel

theorem march (k : Nat) (i : Fin 4) (x : Word) :
    ∃ t, Reply (zeros (k+2) ++ (post i ++ x))
      (zeros (k+2-spent i) ++ (post (later i) ++ t)) := by
  obtain ⟨t,a⟩ := checked (over i) x
  rw [List.append_assoc,List.append_assoc] at a
  refine ⟨t,?_⟩
  have g : spent i ≤ 2 := (by decide : ∀ j, spent j ≤ 2) i
  have h := Reply.pref a (k+2-spent i)
  rw [← List.append_assoc (zeros _),← pad_add,Nat.sub_add_cancel (by omega)] at h
  exact h

theorem continue_ok (n k : Nat) (i : Fin 4) (x : Word) :
    Verdict (fuel n ++ (zeros (k+2) ++ (post i ++ x))) true := by
  induction n generalizing k i x with
  | zero =>
    obtain ⟨_,u⟩ := march k i x
    exact .yes u
  | succ n ih =>
    obtain ⟨t,u⟩ := march k i x
    apply (u.step n).apply
    have d := ih (k+2-spent i) (later i) t
    rw [Nat.add_comm (k+2-spent i) 2,pad_add,List.append_assoc (zeros 2)] at d
    exact d

theorem execute (h : Answer x b) (n k : Nat) :
    Verdict (fuel n ++ (zeros (k+2) ++ (switch ++ x))) b := by
  cases h with
  | success a =>
    obtain ⟨t,u⟩ := exitQ a
    rw [List.append_assoc] at u
    have g : Reply (zeros (k+2) ++ (switch ++ x))
        (zeros k ++ (post 0 ++ t)) := by
      rw [pad_add,List.append_assoc]
      exact Reply.pref u k
    cases n with
    | zero => exact .yes g
    | succ n =>
      apply (g.step n).apply
      have d := continue_ok n k 0 t
      rw [Nat.add_comm k 2,pad_add,List.append_assoc (zeros 2)] at d
      exact d
  | failed d =>
    apply Verdict.no_fueled
    apply Verdict.no
    intro z t
    have loss : ∀ (m : Nat) (w y : Word), Acts [O] (zeros m ++ w) y → Live.Success w := by
      intro m w y a
      induction m generalizing y with
      | zero => exact ⟨_,(one_iff _ _).mp a⟩
      | succ m ih =>
        rw [zeros,copies,List.append_assoc] at a
        have v := peel_back _ (readRecord 2) a
        cases v with | call j _ => exact ih _ (.call j (.nil _))
    have step : zeros (k+2) ++ (switch ++ x) =
        zeros (k+1) ++ ((record 2 ++ switch) ++ x) := by
      rw [zeros,shift,List.append_assoc]; rfl
    rw [step] at t
    obtain ⟨u,j⟩ := loss _ _ _ t
    have f := peel_back _ startQ (.call j (.nil _))
    obtain ⟨_,l,_⟩ := f.parts
    exact d _ l

def input (n : Nat) (ds : List Bool) :=
  fuel n ++ (records (2 :: all ds) ++ (reader ++ [O]))

def accepts (n : Nat) (ds : List Bool) :=
  decide (n < (payload ds).length + 2) || oddRun ds

theorem classify (n : Nat) (ds : List Bool) : Verdict (input n ds) (accepts n ds) := by
  have h := changeover ds [O]
  have size : (all ds).length = (payload ds).length+2 := rfl
  by_cases less : n < (all ds).length
  · rw [accepts,← size,decide_eq_true less,Bool.true_or]
    exact h.early [2] less
  · rw [accepts,← size,decide_eq_false less,Bool.false_or]
    let m := n - (all ds).length
    have g := h.drain [2] m
    rw [show m + (all ds).length = n by unfold m; omega] at g
    apply g.apply
    have v := execute (runQ ds) m (2*(all ds).length-1)
    rw [show 2*(all ds).length-1+2 = 2*(all ds).length+1 by omega,
      zeros,shift,List.append_assoc (copies _ _)] at v
    exact v

theorem both (n : Nat) (ds : List Bool) :
    (HaltsFrom Live.T19Machine 0 ⟨[O,I,I,I],I,chunk 0 (input n ds)⟩ ↔ accepts n ds = true) ∧
    (HaltsFrom Sister.M 0 (Sister.input (input n ds)) ↔ accepts n ds = true) :=
  (classify n ds).physical

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Emit
