import Decidability.M4N2.CDScan.Plain.Meaning

/-!
# Recovering the two steps from a scan result
-/

namespace Decidability.M4N2.CDScan.Plain

open Decidability.M4N2.CDScan Variant Utmost

open Kind Out

variable {x y : Word} {t : Out}

def View (x : Word) : Out → Prop
  | a y => ∃ w, x = O :: w ∧ Flip w y
  | b y => Down x (I :: I :: y)
  | c y => Up x y ∨ ∃ w, y = O :: w ∧ Even w ∧ Down x (P w)

theorem View.one (g : View x t) : View (I :: x) (push plain t) := by
  cases t with
  | a =>
    obtain ⟨_,rfl,h⟩ := g
    exact .base h
  | b => exact Or.inl (.lift g)
  | c =>
    rcases g with h | ⟨_,rfl,_,h⟩
    · exact Or.inr ⟨_,rfl,h.even.2,.lower h⟩
    exact Or.inl (.lift h)

theorem View.call (g : View x (c y)) (h : View y t) : View (P x) (push plain t) := by
  rcases g with p | ⟨w,rfl,e,p⟩
  · cases t with
    | a =>
      obtain ⟨_,rfl,f⟩ := h
      exact False.elim (f.even.1.disjoint p.even.2)
    | b => exact Or.inl (.next p h)
    | c =>
      rcases h with q | ⟨_,rfl,_,q⟩
      · exact Or.inr ⟨_,rfl,q.even.2,.twice p q⟩
      exact Or.inl (.next p q)
  · cases t with
    | a =>
      obtain ⟨_,f,g⟩ := h
      cases f
      exact .wrap p (.pair g)
    | b => exact False.elim (e.disjoint (Move.even h).1)
    | c =>
      rcases h with q | ⟨_,_,_,q⟩ <;> exact False.elim (e.disjoint q.even.1)

theorem classify (p : Eval plain x t) : View x t := by
  induction p with
  | hit => exact ⟨_,rfl,.one⟩
  | one _ ih => exact View.one ih
  | pass _ ih =>
    obtain ⟨_,rfl,g⟩ := ih
    exact ⟨_,rfl,.pair g⟩
  | keep _ _ ih => exact .wrap ih .one
  | call _ p _ ih jh =>
    cases p with
    | onC => exact View.call ih jh
    | onB e => exact False.elim (e rfl)

theorem return_cases (p : Return plain x y) : Up x y ∨ ∃ w, y = O :: w ∧ Even w ∧ Down x (P w) := by
  obtain ⟨_,f,h⟩ := p
  cases h with
  | onC => exact classify f
  | onB e => exact False.elim (e rfl)

theorem return_even (p : Return plain x y) : Even x := by
  rcases return_cases p with g | ⟨_,_,_,g⟩ <;> exact g.even.1

theorem up_iff : Up x y ↔ Return plain x y ∧ Even y := by
  refine ⟨fun h => ⟨up_return h,h.even.2⟩, ?_⟩
  rintro ⟨p,h⟩
  rcases return_cases p with g | ⟨_,rfl,e,_⟩
  · exact g
  exact False.elim (e.disjoint h)

theorem down_iff : Down x y ↔ Up (I :: x) y := by
  exact ⟨Move.lift,fun h => by cases h; assumption⟩

end Decidability.M4N2.CDScan.Plain
