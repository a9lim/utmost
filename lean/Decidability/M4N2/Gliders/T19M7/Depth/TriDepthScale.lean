import Decidability.M4N2.Gliders.T19M7.Depth.TriDepthGold

/-!
# Sharp Fibonacci bands for the values of trit words
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth

open W Result Joint Suffix Reverse Rays Tiles.Golden
variable {x y z u v w a b c r s : W} {m n j k d l p : Nat} {t₁ : Result}

/-- Fibonacci numbers starting at F₁. -/
def fib : Nat → Nat
 | 0 => 1
 | 1 => 1
 | k+2 => fib k+fib (k+1)

theorem fib_up (k) : fib k≤fib (k+1) := by
  cases k with
  | zero => exact Nat.le_refl _
  | succ k => rw [show k+1+1=k+2 from rfl, fib.eq_3 k]; omega

theorem fib_le (p : m≤n) : fib m≤fib n := by
  induction p with
  | refl => exact Nat.le_refl _
  | step t ih => exact Nat.le_trans ih (fib_up _)

theorem fib_pos (k) : 1≤fib k := fib_le (Nat.zero_le k)

theorem fib_size (k) : k≤fib k := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    match k with
    | 0 | 1 => decide
    | j+2 =>
      have := ih (j+1) (by omega)
      have := fib_pos j
      rw [fib]; omega

theorem fib_val (x) :
    fib (width x)≤value x+1 ∧ value x+1≤fib (width x+1) ∧
    fib (width x+1)≤q (value x)+1 ∧ q (value x)+2≤fib (width x+2) := by
  induction x with
  | e => rw [width,value,q_zero]; decide
  | o x ih | i x ih | t x ih =>
    simp only [width,value]
    first
    | rw [(on_lo _).2,(on_lo _).1]
    | rw [(on_hi _).2,(on_hi _).1]
    | rw [(on_lock _).2,(on_lock _).1]
    repeat rw [q4]
    repeat rw [q3]
    repeat rw [twice]
    simp only [fib, ←Nat.add_assoc] at ih ⊢
    refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem fib_code (x) : fib (width x+3)<codeN x ∧ codeN x<fib (width x+4) := by
  rw [codeN,on_core,q3]
  have := fib_val x
  simp only [fib, ←Nat.add_assoc] at this ⊢
  constructor <;> omega

theorem by_size (h : width x<width y) : codeN x<codeN y := by
  have := fib_code x
  have := fib_code y
  have := fib_le (show width x+4≤width y+3 by omega)
  omega

theorem Small.less (h : Small d x) : dec x<fib (d+4) := by
  obtain ⟨u,v,⟨z,rfl⟩,l,t⟩ := h
  have := fib_le (show width u+4≤d+4 by omega)
  have := fib_code u
  rw [dec_data t (by simp)]
  unfold dec; omega

theorem small_at (p : Pass x) (h : dec x≤fib (d+3)) : Small (d+2) x := by
  obtain ⟨y,a⟩ := p
  obtain ⟨u,l,r⟩ := cut d x
  rcases r with r|r
  · rw [r] at l
    exact ⟨_,_,Pre.self _,l,a⟩
  have := fib_le (show d+3≤width (takeW d x)+3 by omega)
  have := fib_code (takeW d x)
  obtain ⟨_,q⟩ := (read_dec a u).mpr (by omega)
  exact ⟨_,_,u,l,q⟩

def Gap (n : Nat) := n-f n
def Gaps (n d : Nat) := ∀ j, Gap (path n j)≤d
def Limited (n) := ∃ d, Gaps n d

theorem arrive (p : Route Takes n x y) : path (codeN x) n=codeN y := by
  induction p with
  | done => rfl
  | more d _ ih =>
    rw [path,codeN,G,H.num d,number,(sides _).1]; exact ih

theorem cap_gap (a : Run n x) (b : Gaps (codeN x) (fib (d+3))) :
    Blocked (d+2) n x := by
  obtain ⟨_,p⟩ := a
  intro j l y g
  have t := b j
  rw [arrive g] at t
  exact small_at (short p l g).step t

theorem limited_end (p : Limited (codeN x)) : Finishes x := by
  obtain ⟨k,s⟩ := p
  have b : Gaps (codeN x) (fib (k+3)) := by
    intro j
    have := s j
    have := fib_size (k+3)
    omega
  cases t : test x (capacity (k+2+1)) with
  | some v => exact ⟨_,_,t⟩
  | none => exact (cap_gap ((absent _ _).mp t).1 b).upper.key.finishes

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth
