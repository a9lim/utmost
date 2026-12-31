import Decidability.M4N2.Narrow.N43.Pass

/-!
# Cutting 00 in the tail of a pass

Leave the initial run of zeros and its terminating 1 unchanged.
Read the rest in digits 1 and 01, stopping at a lone zero.
A pass either loses a lone zero or acts on the cut word by a
digit rule. This includes a lone zero at the end of a finite list.
-/

namespace Decidability.M4N2.Narrow.N43

open Op Utmost

inductive Digit : Op → Word → Word → Prop where
  | aOne {x y z} : Digit f x y → Digit s y z → Digit a (I :: x) z
  | aPair {x y z} : Digit a x y → Digit s y z → Digit a (P x) z
  | sMore {x y} : Digit a x y → Digit s x (O :: y)
  | sEnd {x y} : Digit d x y → Digit s (O :: x) (J y)
  | fOne {x y} : Digit f x y → Digit f (O :: x) (O :: y)
  | fEnd {x} : Digit f (I :: x) (I :: O :: x)
  | dEnd {x} : Digit d (I :: x) (O :: x)
  | dPair {x y} : Digit d x y → Digit d (P x) (I :: y)

def digits : Word → Word
  | 1 :: x => O :: digits x
  | 0 :: 1 :: x => I :: digits x
  | _ => []

def bad : Word → Nat
  | 1 :: x => bad x
  | 0 :: 1 :: x => bad x
  | 0 :: x => bad x + 1
  | _ => 0

def front : Word → Word
  | 0 :: x => O :: front x
  | 1 :: x => I :: digits x
  | _ => []

def cost : Word → Nat
  | 0 :: x => cost x
  | 1 :: x => bad x
  | _ => 0

theorem smaller (x) : cost x ≤ bad x := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons i x ih =>
    rcases bit i with rfl | rfl
    · match x with
      | [] => exact Nat.zero_le _
      | j :: x =>
        rcases bit j with rfl | rfl
        · exact Nat.le.step ih
        exact Nat.le_refl _
    exact Nat.le_refl _

theorem drop (x) : cost x < bad (P x) :=
  Nat.lt_succ_of_le (smaller (O :: x))

def src (o : Op) (x : Word) : Word := match o with
  | f => digits x
  | _ => front x

def dst (o : Op) (y : Word) : Word := match o with
  | d => digits y
  | _ => front y

def input (o : Op) (x : Word) : Nat := match o with
  | f => bad x
  | _ => cost x

def output (o : Op) (y : Word) : Nat := match o with
  | d => bad y
  | _ => cost y

theorem project {o x y} (t : Pass o x y) :
    output o y ≤ input o x ∧ (output o y = input o x → Digit o (src o x) (dst o y)) := by
  induction t with
  | @aOne x y z _ _ ih jh =>
    have i : cost y ≤ bad x := ih.1
    have j : cost z ≤ cost y := jh.1
    refine ⟨Nat.le_trans j i,fun e => ?_⟩
    change cost z = bad x at e
    exact .aOne (ih.2 (show cost y = bad x by omega)) (jh.2 (show cost z = cost y by omega))
  | @aPair x y z _ _ ih jh =>
    have i : cost y ≤ cost x := ih.1
    have j : cost z ≤ cost y := jh.1
    refine ⟨Nat.le_trans j i,fun e => ?_⟩
    change cost z = cost x at e
    exact .aPair (ih.2 (show cost y = cost x by omega)) (jh.2 (show cost z = cost y by omega))
  | sMore _ ih => exact ⟨ih.1,fun e => .sMore (ih.2 e)⟩
  | sEnd _ ih => exact ⟨ih.1,fun e => .sEnd (ih.2 e)⟩
  | fOne _ ih => exact ⟨ih.1,fun e => .fOne (ih.2 e)⟩
  | fEnd => exact ⟨Nat.le_refl _,fun _ => .fEnd⟩
  | @fPair x y _ ih =>
    have g : cost y < bad (P x) := Nat.lt_of_le_of_lt ih.1 (drop x)
    exact ⟨Nat.le_of_lt g,fun e => False.elim (Nat.ne_of_lt g e)⟩
  | dEnd => exact ⟨Nat.le_refl _,fun _ => .dEnd⟩
  | dPair _ ih => exact ⟨ih.1,fun e => .dPair (ih.2 e)⟩

def Jump (y x : Word) : Prop := Digit a x y
def DigitTermination := ∀ x, Acc Jump x

theorem pass_of_digits (h : DigitTermination) : ∀ x, Acc Step x := by
  suffices ∀ n, ∀ x, cost x < n → Acc Step x from fun x => this _ x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    suffices ∀ u, Acc Jump u → ∀ x, front x = u → cost x < n+1 → Acc Step x from
      fun x => this _ (h _) x rfl
    intro u hu
    induction hu with
    | intro u _ jh =>
      intro x hx hn
      subst u
      constructor
      intro y p
      have g := project p
      rcases Nat.lt_or_eq_of_le (show cost y ≤ cost x from g.1) with r | r
      · exact ih y (by omega)
      exact jh _ (g.2 r) y rfl (by omega)

theorem remaining_of_digits (h : DigitTermination) : Remaining :=
  remaining_of_pass (pass_of_digits h)

theorem decided_of_digits (h : DigitTermination) :
    MachineDecidedBy (TM.ofCode 4 2 244127965) (decider (remaining_of_digits h)) :=
  decided_of _

end Decidability.M4N2.Narrow.N43
