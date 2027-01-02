import Decidability.M4N2.CDScan.Plain.Rules

/-!
# The two steps agree with the physical scan
-/

namespace Decidability.M4N2.CDScan.Plain

open Decidability.M4N2.CDScan Variant Utmost

open Kind Out

variable {x y z : Word} {k : Kind}

def Meaning : Kind → Word → Word → Prop
  | up, x, y => Eval plain x (c y)
  | down, x, y => ∃ t, Eval plain x t ∧ push plain t = c y

theorem wrap_eval (p : Meaning down x y) (f : Flip y z) : Meaning down (P x) z := by
  obtain ⟨t,h,e⟩ := p
  cases t with
  | a => cases e
  | b =>
    cases e
    cases f
    exact ⟨_, .keep rfl h, rfl⟩
  | c w =>
    cases e
    cases f with
    | pair g => exact ⟨_, .call h .onC g.eval, rfl⟩

theorem Move.meaning (p : Move k x y) : Meaning k x y := by
  induction p with
  | base f => exact ⟨_, .one f.eval, rfl⟩
  | lift _ h =>
    obtain ⟨_,g,e⟩ := h
    rw [Meaning, ← e]
    exact Eval.one g
  | lower _ h => exact ⟨_, .one h, rfl⟩
  | wrap _ f h => exact wrap_eval h f
  | next _ _ h g =>
    obtain ⟨_,f,e⟩ := g
    rw [Meaning, ← e]
    exact Eval.call h .onC f
  | twice _ _ h g => exact ⟨_, .call h .onC g, rfl⟩

theorem up_eval (p : Up x y) : Eval plain x (c y) := p.meaning

theorem down_eval (p : Down x y) : Eval plain (I :: x) (c y) := up_eval (.lift p)

theorem Move.unique (p : Move k x y) (q : Move k x z) : y = z := by
  cases k
  · exact Out.c.inj ((up_eval p).unique (up_eval q))
  exact Out.c.inj ((down_eval p).unique (down_eval q))

theorem disjoint (p : Up x y) (q : Down x z) : False := by
  have e := (down_eval q).unique (.one (up_eval p))
  cases e
  exact p.even.2.disjoint q.even.2

theorem up_return (p : Up x y) : Return plain x y := ⟨_,up_eval p,.onC⟩

theorem up_size (p : Up x y) : y.length = x.length + 1 := (up_return p).size

theorem down_size (p : Down x y) : y.length = x.length + 2 := up_size (.lift p)

end Decidability.M4N2.CDScan.Plain
