import Decidability.M4N2.Gliders.T19M7.Seeds.TriSeedClip

/-!
# Lifting the two finite tests for generated seeds to arbitrary M7 inputs
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

def Found (k n : Nat) := ∃ i j, 14+2*j ≤ k ∧ clip (13+2*j) (nth i n)=root j

def Seen (m n : Nat) := ∃ i j, 14+2*j ≤ m+1 ∧ clip (13+2*j) (atBit m i n)=root j

theorem seen (p : Safe m n) : Seen m n ↔ Found (m+1) n := by
  constructor
  · rintro ⟨i,j,l,b⟩
    rw [p.project,clip_smaller (by omega)] at b
    exact ⟨_,_,l,b⟩
  · rintro ⟨i,j,l,b⟩
    exact ⟨i,j,l,by rw [p.project,clip_smaller (by omega),b]⟩

theorem Found.enlarge (h : Found k n) (l : k≤m) : Found m n := by
  obtain ⟨i,j,u,t⟩ := h
  exact ⟨_,_,by omega,t⟩

theorem Found.before (h : Found k (nth i n)) : Found k n := by
  obtain ⟨a,j,l,b⟩ := h
  exact ⟨i+a,j,l,by rw [nth_sum,b]⟩

theorem Found.extend (h : Found k (clip m n)) (p : LiveAt (clip m n)) (l : k≤m+1) :
    Found k n := by
  obtain ⟨i,j,u,t⟩ := h
  refine ⟨i,j,u,?_⟩
  have g : clip m (nth i n)=clip m (nth i (clip m n)) := by
    rw [truncate_live p,clip_split,Nat.mul_left_comm,clip,Nat.add_mul_mod_self_left]; rfl
  rw [← clip_smaller (j:=m) (by omega),g,clip_smaller (by omega),t]

theorem Found.drift (h : Found k n) :
    ∃ i j a, 14+2*j≤k ∧ ∀ l, nth (i+l) n=root j+stride j*(2^l*a) := by
  obtain ⟨i,j,u,t⟩ := h
  have f : nth i n=root j + stride j*(nth i n / stride j) := by
    rw [← t,clip,show 13+2*j+1=14+2*j by omega,stride]
    exact (Nat.mod_add_div _ _).symm
  exact ⟨i,j,_,u,fun l => by rw [nth_sum,f,ray]⟩

def Low (k : Nat) := ∀ m s r, m+1≤k → Generated s → r+s=2^(m+1) →
  Safe m r → Seen m r

def High (k : Nat) := ∀ s r, Generated s → s<2^k → r+s=2^(k+1) →
  LiveAt r → Bounded r (2^k-1) → Found k r

theorem Low.sound (a : Low k) (p : Safe m n) (b : m+1≤k) : Found k n := by
  obtain ⟨l,i,s,u,g,h,t⟩ := seed_visited p
  have q := h.tail i
  rw [h.project] at q
  have d := (seen q).mp (a l s _ (by omega) g t q)
  exact (d.extend q.live (Nat.le_refl _)).before.enlarge (by omega)

theorem covered (a : Low (m+1)) (b : High (m+1)) (h : LiveAt n)
    (p : Bounded n d) (l : d<2^(m+1)) : Found (m+1) n := by
  by_cases q : testClip m n=true
  · exact a.sound ((testClip_spec _ _).mp q) (Nat.le_refl _)
  obtain ⟨i,s,r,g,v,t,rfl,f,u⟩ := wide_seed h p l (fun x => q ((testClip_spec _ _).mpr x))
  have w := b _ _ g v t f (fun i => Nat.le_trans (u i) (by omega))
  exact (w.extend f (by omega)).before

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed
