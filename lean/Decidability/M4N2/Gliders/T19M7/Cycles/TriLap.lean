import Decidability.M4N2.Gliders.T19M7.Cycles.TriBiject

/-!
# Counting the markers on an infinite M7 trajectory

A return from N(ε),w to an overflow marker after m units of growth
identifies the whole program at the m-th restart.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

abbrev Site (n : Nat) (s : Word) : Engine.Pair := (callT (t (Block.zeros n e)),s)
abbrev Enter (w : Word) : Engine.Pair := (go (exit e),w)
abbrev After (n : Nat) (s : Word) : Engine.Pair :=
  (go (nextW (t (push (Block.zeros n e)))),s)
abbrev Goes := Trace (i e)

theorem spill (n s) : Spill (Site n s) := ⟨_,rfl⟩

theorem measure (n s) : total (Site n s) = (wrap n s).length+1 := by
  simp only [wrap,total,mass,width,width_zero,length_put,List.length_cons]
  omega

theorem measure_after (n s) : total (After n s) = (wrap n s).length+2 := by
  simp only [wrap,total,mass,score,width,width_first,length_put,List.length_cons]
  omega

theorem site_eq (p : Site n s=Site j w) : n=j ∧ s=w := by
  obtain ⟨a,rfl⟩ := Prod.mk.inj p
  have t := congrArg width (W.t.inj (Engine.State.callT.inj a))
  rw [width_zero,width_zero] at t
  exact ⟨by omega,rfl⟩

theorem from_after (p : Goes (Enter (wrap n s)) (Site j w))
    (h : (wrap n s).length < (wrap j w).length) :
    Goes (After n s) (Site j w) := by
  rcases (Travel.init n s).aligned p with t|t
  · exact t
  · have eq := sep (spill j w) t (by
      change total (After n s) ≤ total (Site j w)
      rw [measure_after,measure]; omega)
    cases eq

theorem after_site (p : Goes (Site n s) (Site j w))
    (h : (wrap n s).length < (wrap j w).length) :
    Goes (After n s) (Site j w) := by
  generalize eq : Site j w=g at p
  cases p with
  | same => obtain ⟨rfl,rfl⟩ := site_eq eq; exfalso; omega
  | more d t => cases d; exact t

inductive March : Nat → Word → Word → Prop where
 | done (w : Word) : March 0 w w
 | more {w t v : Word} {m : Nat} :
     Space.probe w 0 = some (I :: t) → March m t v → March (m+1) w v

theorem size (a : Space.probe w 0 = some (I :: p)) :
    p.length=w.length+1 := by
  rw [Space.probe,put,List.append_nil] at a
  have := Space.prefix_cost _ a
  rw [List.length_cons] at this; omega

theorem March.len (a : March m w p) : p.length=w.length+m := by
  induction a with
  | done => omega
  | more t _ ih => have := size t; omega

theorem March.move (a : March (m+1) w p) :
    ∃ t, Space.probe w 0 = some (I :: t) ∧ March m t p := by
  cases a; exact ⟨_,by assumption,by assumption⟩

theorem March.zero (a : March 0 w p) : w=p := by cases a; rfl

theorem March.num (a : March m w p) :
    nth m (Double.Seven.start w) = Double.Seven.start p := by
  induction a with
  | done => rfl
  | more h _ ih => rw [nth,(returned h).1,mi,ih]

def Advances (w : Word) := ∃ v, Space.probe w 0 = some (I :: v)

theorem formed (p : Space.probe w 0 = some (I :: q)) (g : Advances q) :
    ∃ n s, q=wrap n s := by
  obtain ⟨k,s,a⟩ := (Cross.action p).1
  cases k with
  | zero => cases (List.cons.inj a).1
  | succ k =>
    rw [put] at a
    cases (List.cons.inj a).2
    rcases natCases k with ⟨j,rfl⟩|⟨j,rfl⟩
    · obtain ⟨v,d⟩ := g
      rw [Space.probe,put,List.append_nil] at d
      cases h : List.length (put I (2*j) (O :: O :: s)) with
      | zero => rw [h,Control.prefixJ] at d; contradiction
      | succ k =>
        rw [h,Space.even_run] at d
        exact ((by decide : O ≠ I) (List.cons.inj (Option.some.inj d)).1).elim
    · exact ⟨_,_,rfl⟩

theorem first_site (h : Space.probe w 0 = some (I :: wrap n s)) :
    Goes (Enter w) (Site n s) := by
  have p : Space.probe w 0 = some (put I (2*n+2) (O :: O :: s)) := h
  have a := Travel.read p
  rwa [Short.padEven] at a

theorem forward (p : March (m+1) w q) (g : Advances q) :
    ∃ n s, q=wrap n s ∧ Goes (Enter w) (Site n s) := by
  induction m generalizing w with
  | zero =>
    obtain ⟨t,a,b⟩ := p.move
    cases b.zero
    obtain ⟨n,s,rfl⟩ := formed a g
    exact ⟨_,_,rfl,first_site a⟩
  | succ m ih =>
    obtain ⟨t,a,b⟩ := p.move
    obtain ⟨n,s,rfl,h⟩ := ih b
    obtain ⟨_,f,_⟩ := b.move
    obtain ⟨j,u,rfl⟩ := formed a ⟨_,f⟩
    have d := from_after h (by have := b.len; omega)
    exact ⟨_,_,rfl,(first_site a).join (.more (.marker _ _) d)⟩

theorem backward (p : Goes (Enter w) (Site n s)) (g : Blank (Enter w))
    (h : (wrap n s).length=w.length+(m+1)) : March (m+1) w (wrap n s) := by
  induction m generalizing w with
  | zero =>
    have a := Travel.recover p g (by rw [measure,h])
    exact .more a (.done _)
  | succ m ih =>
    obtain ⟨j,u,a,t⟩ := forcesP g
    have e : Space.probe w 0 = some (I :: wrap j u) := a
    have l := size e
    have d : Goes (Site j u) (Site n s) := by
      rcases t.aligned p with q|q
      · exact q
      · have d : total (Site n s) ≤ total (Site j u) := q.mono
        rw [measure,measure] at d
        exfalso; omega
    have k := after_site d (by omega)
    have f := (Travel.init j u).join k
    exact .more e (ih f (f.blank.mpr (p.blank.mp g)) (by omega))

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
