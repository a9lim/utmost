import Decidability.M4N2.Gliders.T19M7.Fixed.TriResidueType
import Decidability.M4N2.Gliders.T19M7.Programs.TriScale

/-!
# The pending word alone identifies a fixed point
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Residue

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
open Travel
variable {d u' : Nat}
variable {c₀ c₁ : Fin 2}

theorem Cut.live (p : Cut n s c₀ x j) : Lap.LiveAt (number n s c₀) := by
  obtain ⟨a,h⟩ := (wave_iff _).mp p.wave
  exact Timer.fixed_live a h

theorem number_succ (n s c₀) : number (n+1) s c₀=4*number n s c₀ := by
  rw [number,number,wrap,wrap,Nat.mul_succ,
    show 2*n+2+1=2*n+1+2 by omega,put,put,List.cons_append,List.cons_append]
  exact Timer.fourfold _

theorem number_add (n m s c₀) : number (n+m) s c₀=4^m*number n s c₀ := by
  induction m with
  | zero => rw [Nat.add_zero,Nat.pow_zero,Nat.one_mul]
  | succ m ih =>
    rw [←Nat.add_assoc,number_succ,ih,Nat.pow_succ,Nat.mul_comm (4^m) 4,Nat.mul_assoc]

theorem Cut.scale (p : Cut n s c₀ x j) (m) :
    Timer.HaltAt 1 (number (n+(m+1)) s c₀) := by
  rw [number_add]; exact Timer.scale_live p.live m

theorem link_one (n m : Nat) :
    cat (Block.ones n e) (Block.ones m e)=Block.ones (n+m) e := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Block.ones,cat,ih,Nat.succ_add,Block.ones]

theorem RunFrom.long (g : RunFrom n s v) (d : v≠hit) (m) :
    ∃ z, RunFrom (n+m) s (Suffix.add v z) := by
  obtain ⟨_,_,a⟩ := run_extend g d
  have t := a e (Block.ones m e)
  rw [Suffix.add,cat,link_one] at t
  exact ⟨_,t⟩

theorem Cut.view (h : Cut n s c₀ x j) : ∃ v, RunFrom n s v ∧ Close x v c₀ := by
  obtain ⟨p,d,v,g,r⟩ := h
  exact ⟨_,(p.extend d).mp g,r⟩

theorem Cut.matching (p : Cut n s c₀ x j) (g : Cut (n+m) s c₁ y k) : c₀=c₁ := by
  obtain ⟨v,a,b⟩ := p.view
  obtain ⟨u,h,r⟩ := g.view
  obtain ⟨z,t⟩ := a.long (by cases b <;> simp) m
  cases h.det t
  cases b <;> cases r <;> rfl

theorem Cut.first (p : Cut n s c₀ x j) (g : Cut m s c₁ y k) : m≤n := by
  by_cases a : n≤m
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le a
    cases p.matching g
    have := g.live
    rw [number_add] at this
    rw [Timer.different p.live this]; omega
  omega

theorem Cut.record (p : Cut n s c₀ x j) (g : Cut m s c₁ y k) :
    n=m ∧ c₀=c₁ ∧ x=y ∧ j=k := by
  obtain rfl : n=m := Nat.le_antisymm (g.first p) (p.first g)
  cases p.matching (m:=0) g
  obtain ⟨_,_,_,a,b⟩ := p.unique g rfl
  exact ⟨rfl,rfl,a,b⟩

theorem Cut.by_trits (p : Cut n s c₀ x j) (g : Cut m w c₁ x k) :
    n=m ∧ s=w ∧ c₀=c₁ ∧ j=k := by
  cases p.1.unique g.1
  obtain ⟨d,a,_,b⟩ := p.record g
  exact ⟨d,rfl,a,b⟩

theorem on_data (p : Suffix.Run shift (exit e) w (nextW x)) :
    Space.probe w 0=none := by
  cases a : Space.probe w 0 with
  | none => rfl
  | some v =>
    obtain ⟨_,_,rfl⟩ := (Cross.action a).1
    have d : Suffix.Run shift (exit e) w hit := Boundary.reaches (Boundary.see a)
    cases p.det d

theorem never_one (g : RunFrom n s (exit y)) :
    Double.Seven.B (number n s I)=0 := by
  apply (Double.Seven.no_return _).mpr
  exact on_data (runsTogether (g.ends (.one (.nil _))) (.zero (.skip _) (.nil _)))

theorem never_zero (g : RunFrom n s (nextW y)) :
    Double.Seven.B (number n s O)=0 := by
  apply (Double.Seven.no_return _).mpr
  exact on_data (runsTogether (g.ends (.zero (.skip _) (.nil _))) (.zero (.skip _) (.nil _)))

theorem Cut.other (p : Cut n s c₀ x j) (h : c₁≠c₀) (m) :
    Double.Seven.B (number (n+m) s c₁)=0 := by
  obtain ⟨v,a,b⟩ := p.view
  obtain ⟨_,t⟩ := a.long (by cases b <;> simp) m
  rcases bit c₁ with rfl|rfl <;> cases b <;> first | contradiction | exact never_zero t | exact never_one t

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Residue
