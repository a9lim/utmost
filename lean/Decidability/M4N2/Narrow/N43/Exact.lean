import Decidability.M4N2.Narrow.N43.Digits

/-!
# Lifting digit jumps back to the tape

The digit system embeds in the physical returns. In particular
a long chain on digits really does give a long chain at the wall.
-/

namespace Decidability.M4N2.Narrow.N43

open Tag Op Utmost

def encode : Word → Word
  | 0 :: x => I :: encode x
  | 1 :: x => U (encode x)
  | _ => []

def expand : Word → Word
  | 0 :: x => O :: expand x
  | 1 :: x => I :: encode x
  | _ => []

def before (o : Op) (x : Word) : Word := match o with
  | f => encode x
  | _ => expand x

def after (o : Op) (y : Word) : Word := match o with
  | d => encode y
  | _ => expand y

theorem lift_digit {o x y} (t : Digit o x y) : Pass o (before o x) (after o y) := by
  induction t with
  | aOne _ _ ih jh => exact .aOne ih jh
  | aPair _ _ ih jh => exact .aPair ih jh
  | sMore _ ih => exact .sMore ih
  | sEnd _ ih => exact .sEnd ih
  | fOne _ ih => exact .fOne ih
  | fEnd => exact .fEnd
  | dEnd => exact .dEnd
  | dPair _ ih => exact .dPair ih

def Realize (o : Op) (x y : Word) : Prop := match o with
  | a => Eval (P x) c (P y)
  | s => ∃ q z, Eval (P x) q z ∧ wrap q z = P y
  | f => ∃ q z, Eval x q z ∧ wrap q z = P y
  | d => Eval (O :: x) b y

theorem realize {o x y} (t : Pass o x y) : Realize o x y := by
  induction t with
  | aOne _ _ ih jh =>
    obtain ⟨_,_,p,e⟩ := ih
    obtain ⟨_,_,q,g⟩ := jh
    have r := Eval.one p
    rw [e] at r
    rw [Realize, ← g]
    exact .nested r q
  | aPair _ _ ih jh =>
    obtain ⟨_,_,q,g⟩ := jh
    rw [Realize, ← g]
    exact .nested ih q
  | sMore _ ih => exact ⟨_,_,ih,rfl⟩
  | sEnd _ ih => exact ⟨_,_,.pair ih,rfl⟩
  | fOne _ ih =>
    obtain ⟨_,_,p,e⟩ := ih
    refine ⟨_,_,.one p,?_⟩
    rw [e]
    rfl
  | fEnd => exact ⟨_,_,.hit,rfl⟩
  | fPair _ ih => exact ih
  | dEnd => exact .hit
  | dPair _ ih => exact .pair ih

abbrev wall (x : Word) := P (expand x)

theorem lift_jump {x y} (h : Jump y x) : Next (wall y) (wall x) :=
  realize (lift_digit h)

theorem wall_step {x y} (h : Jump y x) :
    Reaches machine (D (wall x) []) (D (wall y) []) := sound (lift_jump h) []

theorem remaining_iff : Remaining ↔ DigitTermination := by
  refine ⟨fun h => ?_,remaining_of_digits⟩
  suffices ∀ u, Acc Next u → ∀ x, wall x = u → Acc Jump x from fun x => this _ (h _) x rfl
  intro u hu
  induction hu with
  | intro u _ ih =>
    intro x e
    subst u
    constructor
    intro y p
    exact ih _ (lift_jump p) y rfl

end Decidability.M4N2.Narrow.N43
