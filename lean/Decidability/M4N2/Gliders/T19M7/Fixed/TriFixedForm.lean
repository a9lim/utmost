import Decidability.M4N2.Gliders.T19M7.Fixed.TriFixedShort
import Decidability.M4N2.Gliders.M7.Tests

/-!
# The level invariant for every positive fixed point
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.ShortFixed

open Double Double.Seven
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B
open Decidability.M4N2.CDScan (R zeros P)
variable {w x y u v : Word} {i l h : Nat}
local notation "V" => Double.Seven.value

def Fixed (w : Word) : Prop := 0<V w ∧ F (V w)=V w

theorem Fixed.forward (h : Fixed w) : ∃ v, R .turn w v ∧ Fixed v ∧ V v=V w := by
  have a : 0<F (V w) := h.2.symm ▸ h.1
  obtain ⟨_,e,r,_⟩ := fixed_pair h.1 h.2
  obtain ⟨v,t⟩ := (Double.Seven.realize a).2 (by rw [e]; exact r.four)
  have f : V v=V w := (Double.Seven.read t).2.2.trans h.2
  exact ⟨v,t,by unfold Fixed; rw [f]; exact h,f⟩

theorem Fixed.full (p : Fixed w) (t : R .turn w v) : V v=V w :=
  (Double.Seven.read t).2.2.trans p.2

theorem Fixed.pair (p : Fixed w) : ∃ x, w=P x := by
  obtain ⟨_,e,r,_⟩ := fixed_pair p.1 p.2
  obtain ⟨_,g,_⟩ := lowPairOf e r.pos
  exact ⟨_,g⟩

theorem form (g : 0<n) (t : F n=n) :
    ∃ a b i j w, n=V (M7.oddPair a b i j w) ∧ M7.Mark 3 b i j w := by
  let x := Double.bits n n
  have eq : V x=n := digits (Nat.le_refl _)
  have h : Fixed x := by unfold Fixed; rw [eq]; exact ⟨g,t⟩
  obtain ⟨u,z⟩ := h.pair
  obtain ⟨x₁,p,h₁,e₁⟩ := h.forward
  obtain ⟨x₂,q,h₂,e₂⟩ := h₁.forward
  obtain ⟨x₃,r,h₃,e₃⟩ := h₂.forward
  obtain ⟨x₄,s,h₄,e₄⟩ := h₃.forward
  obtain ⟨_,f,_⟩ := h₄.forward
  rw [z] at p
  have a := (((M7.Level.of_pair p q).next q).next r).next s
  obtain ⟨a,b,i,j,w,v,d⟩ := a.open_pair f
  exact ⟨a,b,i,j,w,by rw [←v,e₄,e₃,e₂,e₁,eq],d⟩

theorem main_code (i j w) : V (M7.oddPair 0 1 (i+1) j w)%512=444 := by
  rw [M7.oddPair,CDScan.frame,M7.oddRun,Nat.mul_succ]
  let u := CDScan.ones (2*i+1) (O::M7.oddRun j w)
  change V (O::O::I::I::I::I::O::I::I::u)%512=444
  simp only [lowI,lowO]; omega

theorem few_pair (j m w) : ¬Fixed (M7.runs 1 0 j m w) := by
  intro p
  have f := p.full (M7.four 0 j m w)
  let t := M7.oddRun j (zeros (2*m) (I::w))
  let s := M7.oddRun 1 (M7.oddRun j (I::CDScan.ones (2*m) (O::w)))
  change V (O::O::I::I::O::s) = V (O::O::I::I::I::I::O::I::O::t) at f
  simp only [lowI,lowO] at f; omega

theorem many_pair (k i j m w) : ¬Fixed (M7.runs (k+2) i j m w) := by
  intro p
  have f := p.full (M7.many k i j m w)
  let s := M7.copies k (M7.oddRun i (M7.A (M7.oddRun j (M7.oddRun m w))))
  let t := CDScan.ones (2*k+3) (O::M7.oddRun i (M7.oddRun j (zeros (2*m) (I::w))))
  rw [M7.runs,M7.evenRun,Nat.mul_add] at f
  change V (O::O::I::I::O::s) = V (O::O::I::I::I::t) at f
  simp only [lowI,lowO] at f; omega

theorem two_pair (i j m w) : ¬Fixed (M7.runs 0 i j m w) := by
  intro p
  have f := p.full (M7.two i j m w)
  let s := M7.oddRun j (M7.oddRun m w)
  let t := M7.oddRun i (M7.oddRun j (zeros (2*m) (I::w)))
  change V (zeros (2*i+2) (M7.B s))=V (O::O::I::I::O::t) at f
  cases i with
  | zero =>
    change V (O::O::I::I::I::I::O::s)=_ at f
    simp only [lowI,lowO] at f; omega
  | succ i =>
    rw [Nat.mul_succ] at f
    change V (O::O::O::O::zeros (2*i) (M7.B s))=_ at f
    simp only [lowI,lowO] at f; omega

theorem covered (p : Fixed (M7.runs b i j m w)) : V (M7.runs b i j m w)%512=444 := by
  match b with
  | 0 => exact (two_pair _ _ _ _ p).elim
  | 1 =>
    cases i with
    | zero => exact (few_pair _ _ _ p).elim
    | succ i => exact main_code i j (zeros (2*m) (I::w))
  | k+2 => exact (many_pair _ _ _ _ _ p).elim

theorem small_tail (p : Fixed (M7.oddPair 0 1 0 0 w)) : False := by
  have r : V (M7.oddPair 0 1 0 0 w)=2048*V w+700 := by
    change V (O::O::I::I::I::I::O::I::O::I::O::w)=_
    simp only [lowI,lowO]; omega
  have d := p.2
  rw [r] at d
  cases w with
  | nil => exact forbidden 0 d
  | cons a w =>
    rcases bit a with rfl|rfl
    · rw [lowO,show 2048*(2*V w)+700=4096*V w+700 by omega] at d
      exact forbidden _ d
    · exact few_pair 0 0 w p

theorem short (p : Fixed (M7.oddPair 0 b i j w)) (h : M7.Mark 3 b i j w) :
    V (M7.oddPair 0 b i j w)%512=444 := by
  rcases h.pair (by decide) with ⟨m,u,rfl⟩|⟨rfl,rfl⟩
  · exact covered (b:=b) (i:=i) (j:=j) (m:=0)
      (w:=CDScan.ones (2*m) (O::u)) p
  cases i with
  | zero => exact (small_tail p).elim
  | succ i => exact main_code i _ _

theorem deep (a b i j w) : V (M7.oddPair (a+1) b i j w)%16=0 := by
  rw [M7.oddPair,CDScan.frame,Nat.mul_succ]
  let r := zeros (2*a) (M7.evenRun b (M7.oddRun i (M7.oddRun j w)))
  change V (O::O::O::O::r)%16=0
  simp only [lowO]; omega

theorem classify (g : n%16≠0) : F n=n ↔ ∃ j, n=root j := by
  constructor
  · intro h
    obtain ⟨a,b,i,j,w,rfl,q⟩ := form (by omega : 0<n) h
    cases a with
    | zero => exact (classified (short ⟨by omega,h⟩ q)).mp h
    | succ a => exact (g (deep _ _ _ _ _)).elim
  · rintro ⟨_,rfl⟩; exact fixed _

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.ShortFixed
