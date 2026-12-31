/-!
# A common right scan of #33, M6 and M7

The machines differ only in B1. Scan 0w in D, and return on the
left neighbour in A, B or C. For B omit the initial 1 in the right
word. The omitted bit is restored in the tape interpretation.

After a return, a pending 1 acts by `push`. With a pending 10, all
C returns and the B returns on M6 and M7 initiate another scan,
on the payload given by `Resume`. The same relation describes
restarts on a blank left half.
-/

namespace Decidability.M4N2.CDScan

inductive Variant where
  | plain | clear | turn
  deriving DecidableEq

open Variant

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev P (x : Word) := O :: O :: x
abbrev T (x : Word) := I :: O :: x
abbrev H (x : Word) := I :: I :: O :: x

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

inductive Out where
  | a (x : Word)
  | b (x : Word)
  | c (x : Word)
  deriving DecidableEq

open Out

def lead : Variant → Fin 2
  | turn => O
  | _ => I

def push (v : Variant) : Out → Out
  | a x => b x
  | b x => c ((if v = plain then I else O) :: lead v :: x)
  | c x => c (O :: x)

inductive Resume : Variant → Out → Word → Prop where
  | onC : Resume v (c x) x
  | onB : v ≠ plain → Resume v (b x) (lead v :: x)

inductive Eval (v : Variant) : Word → Out → Prop where
  | hit : Eval v (O :: I :: x) (a (H x))
  | one : Eval v x t → Eval v (I :: x) (push v t)
  | pass : Eval v x (a y) → Eval v (P x) (a (I :: I :: y))
  | keep : v = plain → Eval v x (b y) → Eval v (P x) (b (O :: I :: y))
  | call : Eval v x t → Resume v t y → Eval v y u → Eval v (P x) (push v u)

def Out.size : Out → Nat
  | a x | c x => x.length
  | b x => x.length + 1

theorem size_push (v t) : (push v t).size = t.size + 1 := by cases t <;> rfl

theorem Resume.size {v t y} (p : Resume v t y) : y.length = t.size := by cases p <;> rfl

theorem Eval.size {v x t} (p : Eval v x t) : t.size = x.length + 1 := by
  induction p with
  | hit => rfl
  | one _ g => rw [size_push, g]; rfl
  | pass _ g | keep _ _ g =>
    simp only [Out.size, P, List.length_cons] at *
    omega
  | call _ p _ g h => rw [size_push, h, p.size, g]; rfl

theorem Resume.unique {v t y z} (p : Resume v t y) (q : Resume v t z) : y = z := by
  cases p <;> cases q <;> rfl

theorem Eval.unique {v x t} (p : Eval v x t) : ∀ {u}, Eval v x u → t = u := by
  induction p with
  | hit => intro u h; cases h; rfl
  | one _ g =>
    intro u h
    cases h with
    | one p => rw [g p]
  | pass _ g =>
    intro u h
    cases h with
    | pass p => cases g p; rfl
    | keep _ p => cases g p
    | call p r _ => cases g p; cases r
  | keep e _ g =>
    intro u h
    cases h with
    | pass p => cases g p
    | keep _ p => cases g p; rfl
    | call p r _ =>
      cases g p
      cases r with
      | onB n => exact False.elim (n e)
  | call _ p _ g h =>
    intro u f
    cases f with
    | pass a => cases g a; cases p
    | keep e a =>
      cases g a
      cases p with
      | onB n => exact False.elim (n e)
    | call a q b =>
      cases g a
      cases p.unique q
      rw [h b]

def Return (v : Variant) (x y : Word) : Prop := ∃ t, Eval v x t ∧ Resume v t y

theorem Return.size {v x y} (p : Return v x y) : y.length = x.length + 1 := by
  obtain ⟨_,g,h⟩ := p
  exact h.size.trans g.size

theorem Return.unique {v x y z} (p : Return v x y) (q : Return v x z) : y = z := by
  obtain ⟨_,g,h⟩ := p
  obtain ⟨_,f,k⟩ := q
  cases g.unique f
  exact h.unique k

end Decidability.M4N2.CDScan
