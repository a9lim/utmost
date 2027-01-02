import Decidability.M4N2.Gliders.T19M7.Fibonacci.TriFib

/-!
# A uniform T19 scalar map

Send 2 to 1 instead of directly to 0. This preserves the answers
and makes the positive Fibonacci interval laws uniform.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Zeck

open Depth Tiles.Golden
variable {n m k j i d b a r s t u v x y z : Nat}

def fall (n) := if n=2 then 1 else f n
def goto (n) := phi (fall n)

theorem fall_eq (d : n≠2) : fall n=f n := if_neg d
theorem goto_eq (d : n≠2) : goto n=G n := by rw [goto,fall_eq d,G]
theorem fall_zero : fall 0=0 := by rw [fall_eq (by decide),stop (by decide)]
theorem fall_one : fall 1=0 := by rw [fall_eq (by decide),stop (by decide)]
theorem fall_two : fall 2=1 := if_pos rfl
theorem goto_zero : goto 0=0 := by rw [goto,fall_zero,phi_zero]
theorem goto_one : goto 1=0 := by rw [goto,fall_one,phi_zero]
theorem goto_two : goto 2=1 := by rw [goto,fall_two,phi_one]

theorem fall_lt (p : 0<n) : fall n<n := by
  by_cases t : n=2
  · rw [t,fall_two]; decide
  rw [fall_eq t]
  have := f_bound n; omega

theorem fall_le (n) : fall n≤n := by
  cases n with
  | zero => rw [fall_zero]; exact Nat.le_refl _
  | succ n => exact Nat.le_of_lt (fall_lt (Nat.succ_pos n))

theorem fall_low (p : n≤1) : fall n=0 := by
  rcases Nat.eq_zero_or_pos n with rfl|a
  · exact fall_zero
  rw [show n=1 by omega,fall_one]

theorem phi_ne (n) : phi n≠2 := by
  by_cases h : n≤1
  · have := phi_le h; rw [phi_one] at this; omega
  have := phi_le (show 2≤n by omega)
  rw [phi_two] at this; omega

theorem goto_twice (n) : goto (goto n)=G (G n) := by
  by_cases h : n=2
  · rw [h,goto_two,goto_one,show G 2=0 by rw [G,stop (by decide),phi_zero],Rays.zero_G]
  rw [goto_eq (show goto n≠2 from phi_ne _),goto_eq h]

theorem simple_map (p : 1<n) (t : ¬Nested n) : fall n=n-1 := by
  by_cases h : n=2
  · rw [h,fall_two]
  rw [fall_eq h,simple (by omega) t]

theorem nested_map (p : 2<n) (t : Nested n) :
    fall n=goto (goto (fall (2*n-phi n))) := by
  rw [fall_eq (by omega),nested p t,goto_twice]
  by_cases h : 2*n-phi n=2
  · have f₀ := stop (n:=0) (by decide)
    have f₁ := stop (n:=1) (by decide)
    have f₂ := stop (n:=2) (by decide)
    rw [h,fall_two,f₂,f₀,phi_zero,f₀,phi_zero,G,G,f₁,phi_zero,f₀,phi_zero]
  rw [fall_eq h]; rfl

theorem unfold_at (p : 1<n) (t : Nested n) :
    2<n ∧ phi (phi (2*n-phi n))=n ∧ fall n=goto (goto (fall (2*n-phi n))) := by
  have h : 2<n := by
    by_cases v : n=2
    · subst n; exact False.elim ((show ¬Nested 2 by
        unfold Nested Z
        rw [show (2:Nat)+1=3 from rfl,show (2:Nat)-1=1 from rfl,phi_three,phi_one]
        decide) t)
    omega
  exact ⟨h,(down h t).2,nested_map h t⟩

theorem step2 (h : 3≤k) : fib k+2≤fib (k+1) := by
  obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
  have t := fib_le (show 2≤i by omega)
  change 2≤fib i at t
  rw [fib.eq_3 i]; omega

theorem floor_le (l : n≤fib k) : phi n≤fib (k+1) := by
  have := phi_le l
  have := center k
  omega

theorem floor_lt (l : n<fib k) : phi n<fib (k+1) := by
  have := phi_lt l
  have := center k
  omega

theorem moved (l : x<fib (k+1)) :
    phi x=phi (fib k+x)-fib (k+1) := by
  cases x with
  | zero =>
    rw [phi_zero,Nat.add_zero]
    have := center k
    omega
  | succ x => rw [translate (Nat.succ_pos _) l,Nat.add_sub_cancel_left]

theorem nested_up (h : 3≤k) (p : 1<n) (l : n≤fib k) :
    Nested (fib k+n) ↔ Nested n := by
  have := step2 h
  have a := translate (k:=k) (x:=n+1) (by omega) (by omega)
  have b := translate (k:=k) (x:=n-1) (by omega) (by omega)
  unfold Nested Z
  rw [Nat.add_assoc,show fib k+n-1=fib k+(n-1) by omega,a,b]
  constructor <;> omega

theorem root_le (h : 1≤k) (p : 0<n) (l : phi (phi n)≤fib (k+2)) : n≤fib k := by
  by_cases a : n≤fib k
  · exact a
  have t := fib_le (show 2≤k+1 by omega)
  change 2≤fib (k+1) at t
  have b := translate (k:=k) (x:=1) (by decide) (by omega)
  rw [phi_one] at b
  have := phi_le (show fib k+1≤n by omega)
  have := inv_upper p
  have h₂ : fib (k+2)=fib k+fib (k+1) := fib.eq_3 k
  omega

theorem floor_cut (h : 3≤k) (p : x=y-fib k) (l : x≤fib k) :
    phi x=phi y-fib (k+1) := by
  by_cases t : x=0
  · have := floor_le (show y≤fib k by omega)
    rw [t,phi_zero]; omega
  have := step2 h
  have a := translate (k:=k) (x:=x) (by omega) (by omega)
  rw [show y=fib k+x by omega,a,Nat.add_sub_cancel_left]

def Law (k) := ∀ n, n≤fib k → fall n=fall (fib k+n)-fib k

theorem Law.any (t : Law k) (p : x=y-fib k) (l : x≤fib k) :
    fall x=fall y-fib k := by
  by_cases h : x=0
  · rw [h,fall_zero]
    have := fall_le y; omega
  rw [show y=fib k+x by omega]
  exact t _ l

theorem Law.next (t : Law k) (h : 3≤k) (p : x=y-fib k) (l : x≤fib k) :
    goto x=goto y-fib (k+1) :=
  floor_cut h (t.any p l) (Nat.le_trans (fall_le x) l)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Zeck
