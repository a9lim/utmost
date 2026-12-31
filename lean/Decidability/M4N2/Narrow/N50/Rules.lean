import Decidability.M4N2.Narrow.DScan.Decided

/-!
# The nested scan of #50

F is the return in D from A on zero. T(w) = F(1w).
If a pass settles there is no further obligation. Otherwise
`Run p w` requires the output of F on w to satisfy p.

    F(0 w)  = 11 w            T(0 w) = 0 T(w)
    F(11 w) = 011 E(w)        T(11 w) = 011 F(w)
    E(1 w)  = F(w)            E(00 w) = F(F(w))

E stops on an empty word, a single 0 or a prefix 01.
-/

namespace Decidability.M4N2.Narrow.N50

open Utmost DScan

/-- Standard-format TM (4, 2): `0LB---_1RC1LC_1RD0LD_1LA0RD`. -/
def machine := DScan.machine I

theorem code_eq : machine.code = 842973857 := by decide +kernel

abbrev Pred := Word → Prop

def Run (p : Pred) (w : Word) : Prop :=
  Stops I w ∨ ∃ x, Pass I w x ∧ p x

def Aux (p : Pred) : Pred
  | [] => True
  | 1 :: w => Run p w
  | [0] => True
  | 0 :: 0 :: w => Run (Run p) w
  | 0 :: 1 :: _ => True

def pair (w : Word) := I :: I :: w
def block (w : Word) := O :: pair w

variable {p q : Pred} {w x : Word}

theorem first (h : p (pair w)) : Run p (O :: w) :=
  .inr ⟨_, passO, h⟩

theorem skip (a : ∀ x, q x → p (O :: x)) (h : Run q (I :: w)) :
    Run p (I :: O :: w) := by
  rcases h with s | ⟨_, b, c⟩
  · exact .inl s.gap
  · exact .inr ⟨_, b.gap, a _ c⟩

theorem finish {u} (a : ∀ x, q x → p (block x)) (h : Run q w)
    (b : ∀ r, Reaches machine (start u r) (start w (I :: I :: O :: r))) :
    Run p u := by
  rcases h with s | ⟨x, e, c⟩
  · exact .inl fun r => Rank.reaches_of_reaches (b r) (s _)
  · exact .inr ⟨_, fun r => ((b r).trans (e _)).trans ⟨7, by cases r <;> rfl⟩, a x c⟩

theorem triple (a : ∀ x, q x → p (block x)) (h : Run q w) :
    Run p (pair (I :: w)) := finish a h (fun _ => ⟨5, rfl⟩)

theorem double (a : ∀ x, q x → p (block x)) (h : Run (Run q) w) :
    Run p (pair (O :: O :: w)) := by
  have b (r) : Reaches machine (start (pair (O :: O :: w)) r)
      (start w (I :: O :: I :: O :: r)) := ⟨4, rfl⟩
  rcases h with s | ⟨x, e, c⟩
  · exact .inl fun r => Rank.reaches_of_reaches (b r) (s _)
  · exact finish a c (fun r => ((b r).trans (e _)).trans ⟨2, rfl⟩)

theorem pairRun (a : ∀ x, q x → p (block x)) (h : Aux q w) :
    Run p (pair w) := by
  match w with
  | [] => exact .inl fun _ => ⟨0, rfl⟩
  | j :: w =>
    rcases bit j with rfl | rfl
    · match w with
      | [] => exact .inl fun _ => ⟨9, rfl⟩
      | k :: w =>
        rcases bit k with rfl | rfl
        · exact double a h
        · exact .inl stopIIOI
    · exact triple a h

/-- Termination of repeated T, with no bound on the number of passes. -/
inductive Again : Word → Prop where
  | stop : Stops I (I :: u) → Again u
  | next : Pass I (I :: u) v → Again v → Again u

theorem again (h : Run Again (I :: w)) : Again w := by
  rcases h with a | ⟨_, b, c⟩
  · exact .stop a
  · exact .next b c

theorem done (h : Run (Done I) w) : Done I w := by
  rcases h with a | ⟨_, b, c⟩
  · exact .stop a
  · exact .next b c

theorem Again.zero (h : Again w) : Again (O :: w) := by
  induction h with
  | stop p => exact .stop p.gap
  | next p _ ih => exact .next p.gap ih

theorem again_gap (n) (h : Run (fun x => Again (zeros (n+1) (pair x))) w) :
    Again (zeros n (pair w)) := by
  have e : Run (fun x => Again (zeros n x)) (I :: pair w) :=
    triple (fun x p => by change Again (zeros n (O :: pair x)); rw [zeros_succ]; exact p) h
  rcases e with b | ⟨_, a, c⟩
  · exact .stop (b.lead n)
  · exact .next (a.lead n) c

theorem again_pair (d : Done I w) (n) : Again (zeros n (pair w)) := by
  induction d generalizing n with
  | stop s => exact again_gap n (.inl s)
  | next p _ ih => exact again_gap n (.inr ⟨_, p, ih _⟩)

theorem four (h : Again w) : Done I (pair (pair w)) := by
  have back (x) (g : Done I (pair (pair x))) : Done I (block x) := .next passO g
  induction h with
  | stop s => exact done (triple back (.inl s))
  | next p _ ih => exact done (triple back (.inr ⟨_, p, ih⟩))

theorem done_block (h : Again w) : Done I (block w) := .next passO (four h)

theorem done_pair (h : Aux Again w) : Done I (pair w) :=
  done (pairRun (fun _ => done_block) h)

end Decidability.M4N2.Narrow.N50
