import Decidability.M4N2.Gliders.T19M7.Iteration.TriWhole

/-!
# Regular languages of the whole P orbit

Finiteness or a single insertion is an exact certificate.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Whole

open Double Double.Seven Lap
open Buffer (powers)
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B
local notation "M" => Double.Seven.start
variable {w x y u v t l : Word} {i h : Nat}
open Timer (Reg PairIn Insert times Ray ray)

def Orbit (w x : Word) := ∃ i, powers w i=some x
def Cert (w : Word) := (∃ i, powers w i=none) ∨ PairIn (Orbit w)

theorem split (p : powers w (a+b)=some x) :
    ∃ y, powers w a=some y ∧ powers y b=some x := by
  cases h : powers w a with
  | none => rw [absent h b] at p; contradiction
  | some y => exact ⟨_,rfl,by rwa [← returns h]⟩

theorem certificate (p : PairIn (Orbit w)) :
    ∃ a j u v t, powers w a=some (u++v) ∧ powers u (j+1)=some (u++t) := by
  obtain ⟨x,y,⟨a,p⟩,⟨b,q⟩,u,v,t,z,rfl,rfl⟩ := p
  have r := length p
  have l := length q
  simp only [List.length_append] at r l
  have := List.length_pos_iff.mpr z
  rw [show b=a+(b-a-1+1) by omega,returns p] at q
  exact ⟨_,_,_,_,_,p,insertion q⟩

theorem copies (p : powers u d=some (u++t)) (k) :
    powers (u++v) (d*k)=some (u++(times t k++v)) := by
  induction k with
  | zero => rw [Nat.mul_zero,times,List.nil_append]; rfl
  | succ k ih =>
    rw [Nat.mul_succ,returns ih,times,List.append_assoc t,← List.append_assoc u t]
    exact append p _

theorem offset (p : powers w a=some (u++v)) (q : powers u d=some (u++t))
    (h : i<d) :
    ∃ y, ∀ k, powers w (a+i+d*k)=some (y++(times t k++v)) := by
  have b := q
  rw [show d=i+(d-i) by omega] at b
  obtain ⟨y,r,_⟩ := split b
  refine ⟨y,fun k => ?_⟩
  rw [show a+i+d*k=a+(d*k+i) by omega,returns p,returns (copies q k)]
  exact append r _

theorem single (w i) : Reg (fun x => powers w i=some x) := by
  cases h : powers w i with
  | none => exact Reg.empty.of_iff (fun _ => ⟨by intro a; contradiction,False.elim⟩)
  | some v => exact (Reg.atom v).of_iff (fun _ => ⟨fun p => (Option.some.inj p).symm,
    fun p => congrArg some p.symm⟩)

theorem from_pair (p : PairIn (Orbit w)) : Reg (Orbit w) := by
  obtain ⟨a,j,u,v,t,r,q⟩ := certificate p
  apply Timer.broken (fun i x => powers w i=some x) a (j+1)
    (Nat.succ_pos _) (fun i _ => single _ i)
  intro i h
  obtain ⟨y,g⟩ := offset r q h
  refine (ray y t v).of_iff ?_
  intro x
  constructor
  · rintro ⟨k,b⟩; rw [g] at b; exact ⟨_,(Option.some.inj b).symm⟩
  · rintro ⟨k,rfl⟩; exact ⟨_,g k⟩

theorem reg_short (p : powers w i=none) : Reg (Orbit w) := by
  refine (Reg.finite (P:=fun k x => powers w k=some x) i (fun k _ => single _ k)).of_iff ?_
  intro x
  constructor
  · rintro ⟨k,g⟩
    refine ⟨k,?_,g⟩
    by_cases h : k<i
    · exact h
    · rw [show k=i+(k-i) by omega,absent p] at g; contradiction
  · rintro ⟨k,_,g⟩; exact ⟨k,g⟩

theorem regular (w) : Reg (Orbit w) ↔ Cert w := by
  constructor
  · intro h
    obtain ⟨n,g⟩ := h.pair
    cases t : powers w (n+1) with
    | none => exact .inl ⟨_,t⟩
    | some x => exact .inr (g _ ⟨_,t⟩ (by have := length t; omega))
  · rintro (⟨_,p⟩|p)
    · exact reg_short p
    · exact from_pair p

theorem immune (p : ¬Cert w) {L} (h : Reg L) (sub : ∀ x, L x → Orbit w x) :
    ∃ b, ∀ x, L x → x.length≤b := by
  obtain ⟨b,t⟩ := h.pair
  exact ⟨b,fun x g => Nat.le_of_not_gt (fun l => p (.inr ((t x g l).map sub)))⟩

theorem zero (v) : powers (O::v) 1=some (O::O::I::v) := by
  change Space.probe (O::v) 0=_
  rw [Space.probe,put,List.append_nil,List.length_cons]
  rfl

theorem pair_zero (p : powers w i=some (O::v)) : PairIn (Orbit w) := by
  have t := returns p 1
  rw [zero] at t
  exact ⟨_,_,⟨_,p⟩,⟨_,t⟩,[O],v,[O,I],by decide,rfl,rfl⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Whole
