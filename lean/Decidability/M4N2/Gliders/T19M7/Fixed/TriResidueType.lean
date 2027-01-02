import Decidability.M4N2.Gliders.T19M7.Fixed.TriResidueFold

/-!
# Recovering the part of a paired call that reaches the boundary
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Residue

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
open Travel
variable {d u' : Nat}

variable {c₀ c₁ : Fin 2}

theorem Close.unique (f : Close x v c₀) (g : Close y v c₁) : x=y := by
  cases f with
  | direct => cases g; rfl
  | late p => cases g with
    | late q => cases p.unique q; rfl
  | early p => cases g with
    | early q => cases p.unique q; rfl

def number (n : Nat) (s : Word) (c₀ : Fin 2) :=
  Double.Seven.start (wrap n (s++[c₀])++[O])

theorem Cut.unique (f : Cut n s c₀ x j) (g : Cut m w c₁ y k)
    (e : number n s c₀ = number m w c₁) :
    n=m ∧ s=w ∧ c₀=c₁ ∧ x=y ∧ j=k := by
  obtain ⟨le,t⟩ := Reverse.form_eq (shortest_eq e)
  obtain ⟨rfl,rfl⟩ := Space.matching t
  obtain rfl : n=m := by omega
  obtain ⟨a,u,_,b,r⟩ := f
  obtain ⟨d,l,_,h,z⟩ := g
  cases Suffix.Run.det ((a.extend u).mp b) ((d.extend l).mp h)
  cases r.unique z
  exact ⟨rfl,rfl,rfl,rfl,by omega⟩

theorem Cut.size (f : Cut n s c₀ x j) :
    2^(width (Band.putTail x j)+2) ≤ number n s c₀ ∧
    number n s c₀ < 2^(width (Band.putTail x j)+3) := by
  have t := bit_length (wrap n (s++[c₀]))
  have a : (wrap n (s++[c₀])).length=width (Band.putTail x j)+1 := by
    obtain ⟨h,d,_⟩ := f
    have := h.length
    simp only [wrap,length_put,List.length_append,List.length_cons,List.length_nil,Band.total]
    omega
  rw [a] at t
  exact t

theorem spill (h : Leaves x s) (f : H (Band.putTail x j) v) (g : v≠hit) :
    ∃ k, score v + k = width x+j+2 ∧ PCall (Band.putTail x j) (add v (Band.tail k)) := by
  have a := Band.loss h.hit f g
  obtain ⟨l,d,t⟩ := Suffix.extend f g
  rw [Band.total] at d
  cases l with
  | zero => exfalso; omega
  | succ k =>
    have q := t (i e) e
    rw [cat_e,show k+1=1+k by omega,asc_add,show asc (i e) 1 e=Band.tail 0 by rfl,Band.next (i e) _ 0 k rfl,Nat.zero_add] at q
    exact ⟨_,by omega,q⟩

theorem link (h : Cut n s c₀ x j) (g : Reads (wrap n (s++[c₀])) y)
    (a : width y+k=width x+j+2) :
    Joined (Band.putTail y k) (number n s c₀) := by
  obtain ⟨l,d,f⟩ := g.padded
  have t := h.1.length
  have b := h.2.1
  simp only [wrap,length_put,List.length_append,List.length_cons,List.length_nil] at d
  obtain rfl : k=l := by omega
  exact ⟨_,h.wave,f,rfl⟩

theorem direct (h : Leaves x s) (a : j+(width x-s.length)=2*n+1)
    (f : H (Band.putTail x j) (nextW (i x))) :
    Joined (i (Band.putTail x j)) (number n s I) ∧ Short.Direct (Band.putTail x j) := by
  have q : Cut n s I x j := ⟨h,a,_,f,.direct _⟩
  have u := (h.extend a).mp f
  have r : Reads (wrap n (s++[I])) (i x) := u.ends (.one (.nil _))
  have g : Joined (i (Band.putTail x j)) (number n s I) :=
    link (k:=j) q r (by rw [width]; omega)
  exact ⟨g,(direct_iff _).mp ((join_trit _).mp ⟨_,g⟩)⟩

theorem late (h : Leaves x s) (a : j+(width x-s.length)=2*n+1)
    (f : H (Band.putTail x j) (nextW (o y))) (g : H y (exit x)) :
    ∃ k, k≤j ∧ width (Band.putTail y k)=width (Band.putTail x j) ∧
      Joined (o (Band.putTail y k)) (number n s I) ∧
      PCall (Band.putTail y k) (exit (Band.putTail x j)) ∧
      PCall (Band.putTail x j) (nextW (o (Band.putTail y k))) := by
  have q : Cut n s I x j := ⟨h,a,_,f,.late g⟩
  have r : Reads (wrap n (s++[I])) (o y) := ((h.extend a).mp f).ends (.one (.nil _))
  obtain ⟨k,d,b⟩ := spill h f (by simp)
  obtain ⟨l,t,u⟩ := Band.transport g (by simp) (i e) k
  simp only [score,width] at t d
  rw [show k+l=j by omega] at u
  exact ⟨k,by omega,by rw [Band.total,Band.total]; omega,
    link (k:=k) q r (by rw [width]; omega),u,b⟩

theorem early (h : Leaves x s) (a : j+(width x-s.length)=2*n+1)
    (f : H (Band.putTail x j) (exit y)) (g : H y (nextW (o x))) :
    ∃ k, k≤j ∧ width (Band.putTail y k)=width (Band.putTail x j)+1 ∧
      Joined (o (Band.putTail x j)) (number n s O) ∧
      PCall (Band.putTail x j) (exit (Band.putTail y k)) ∧
      PCall (Band.putTail y k) (nextW (o (Band.putTail x j))) := by
  have q : Cut n s O x j := ⟨h,a,_,f,.early g⟩
  have r : Reads (wrap n (s++[O])) (o x) :=
    ((h.extend a).mp f).ends (.zero (.work g) (.nil _))
  obtain ⟨k,d,b⟩ := spill h f (by simp)
  obtain ⟨l,t,u⟩ := Band.transport g (by simp) (i e) k
  simp only [score,width] at t d
  rw [show k+l=j by omega] at u
  exact ⟨k,by omega,by rw [Band.total,Band.total]; omega,
    link (k:=j) q r (by rw [width]; omega),b,u⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Residue
