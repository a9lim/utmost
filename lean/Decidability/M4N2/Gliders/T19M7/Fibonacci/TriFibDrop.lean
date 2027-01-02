import Decidability.M4N2.Gliders.T19M7.Fibonacci.TriFibMap

/-!
# Fibonacci truncation laws for any number of steps
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Zeck

open Depth Tiles.Golden
variable {n m k j i d b a r s t u v x y z : Nat}

local instance (n : Nat) : Decidable (Nested n) := by unfold Nested; infer_instance

theorem shift_arg (h : 3≤k+2) (p : 0<n) (l : n≤fib (k+2)) :
    2*(fib (k+2)+n)-phi (fib (k+2)+n)=fib k+(2*n-phi n) := by
  have := step2 h
  rw [translate p (by omega)]
  have t : fib (k+2)=fib k+fib (k+1) := fib.eq_3 _
  have t₁ : fib (k+2+1)=fib (k+1)+fib (k+2) := fib.eq_3 _
  have := shape n; omega

theorem base_case (h : 3≤k) (l : n≤fib k) (p : 1<n → ¬Nested n) :
    fall n=fall (fib k+n)-fib k := by
  by_cases t : 1<n
  · have g := p t
    have e : ¬Nested (fib k+n) := fun r => g ((nested_up h t l).mp r)
    rw [simple_map t g,simple_map (by omega) e]
    omega
  rw [fall_low (by omega)]
  by_cases a : n=0
  · have := fall_le (fib k+n); omega
  have := fall_lt (show 0<fib k+n by omega)
  omega

theorem four : phi 4=6 :=
  phi_eq (by decide) (by decide) (by unfold Tiles.Golden.Fits; decide)

theorem fall4 : fall 4=0 := by
  have d : Rays.core 0=4 := by
    rw [on_core,Rays.q_zero,Rays.q_zero,Rays.q_zero]
  rw [fall_eq (by decide),←d,Rays.f_zero]

theorem small_core (p : 1<n) (l : n≤5) (g : Nested n) : n=4 := by
  obtain ⟨t,a⟩ := (nested_iff).mp ⟨p,g⟩
  change n=Rays.core t at a
  rw [on_core] at a
  by_cases b : t=0
  · rw [b,Rays.q_zero,Rays.q_zero,Rays.q_zero] at a; exact a
  have := Rays.q_grow (show 0<t by omega)
  rw [q3] at a
  omega

theorem first3 : Law 3 := by
  intro n l
  apply base_case (by decide) l
  intro p h
  have t := small_core p (Nat.le_trans l (by decide)) h
  change n≤3 at l
  omega

theorem first4 : Law 4 := by
  intro n l
  by_cases g : n=4
  · subst n
    by_cases h : Nested 4
    · have a := (nested_up (k:=4) (by decide) (by decide : 1<4) l).mpr h
      rw [fall4,nested_map (by decide) a,shift_arg (k:=2) (by decide) (by decide) l,four]
      change 0=goto (goto (fall 4))-_
      rw [fall4,goto_zero,goto_zero,Nat.zero_sub]
    exact base_case (by decide) l (fun _ => h)
  exact base_case (by decide) l (fun p t => g (small_core p l t))

theorem pair_drop (h : 3≤k) (a : Law k) (b : Law (k+1)) : Law (k+2) := by
  intro n l
  by_cases g : 1<n ∧ Nested n
  · have d := (nested_up (k:=k+2) (by omega) g.1 l).mpr g.2
    have ⟨p,t,u⟩ := unfold_at g.1 g.2
    rw [u,nested_map (by omega) d,shift_arg (by omega) (by omega) l]
    have x := (down p g.2).1
    have m := root_le (k:=k) (by omega) (by omega : 0<2*n-phi n) (by rw [t]; exact l)
    have v := Nat.le_trans (fall_le _) m
    exact b.next (by omega) (a.next h (a _ m) v) (floor_le (Nat.le_trans (fall_le _) v))
  exact base_case (by omega) l (fun p t => g ⟨p,t⟩)

theorem drops (i) : Law (3+i) ∧ Law (3+i+1) := by
  induction i with
  | zero => exact ⟨first3,first4⟩
  | succ i ih => exact ⟨ih.2,pair_drop (k:=3+i) (by omega) ih.1 ih.2⟩

theorem drop (h : 3≤k) : Law k := by
  rw [show k=3+(k-3) by omega]
  exact (drops _).1

theorem goto_le (h : x≤fib k) : goto x≤fib (k+1) :=
  floor_le (Nat.le_trans (fall_le _) h)

theorem direct (h : 3≤k) (p : x=y-fib k) (l : x≤fib k) (e : x≠2) :
    f x=f y-fib k := by
  by_cases a : y=2
  · have := fib_le h
    change 3≤fib k at this
    rw [show x=0 by omega,stop (by decide : (0:Nat)≤2)]
    have := f_le y; omega
  rw [←fall_eq e,←fall_eq a]
  exact (drop h).any p l

theorem advance (h : 3≤k) (p : x=y-fib k) (l : x≤fib k) (e : x≠2) :
    G x=G y-fib (k+1) :=
  floor_cut h (direct h p l e) (Nat.le_trans (f_le _) l)

theorem gap (h : 3≤k) (p : x=y-fib k) (l : x≤fib k) (e : x≠2) :
    Gap x=min x (Gap y) := by
  have := direct h p l e
  have := f_le y
  unfold Gap; omega

theorem steps_drop (h : 3≤k) (p : x=y-fib k) (l : x≤fib k) (e : x≠2) (j) :
    path x j=path y j-fib (k+j) := by
  induction j generalizing x y k with
  | zero => exact p
  | succ j ih =>
    rw [path,path,show k+(j+1)=k+1+j by omega]
    exact ih (by omega) (advance h p l e) (floor_le (Nat.le_trans (f_le _) l)) (phi_ne _)

open Utmost
theorem read_drop (h : 3≤k) (p : x=y-fib k) (l : x≤fib k) (e : x≠2) (w : Word) :
    read x w=read y w-fib (k+w.length) := by
  induction w generalizing x y k with
  | nil => exact p
  | cons i w ih =>
    rw [read,read,List.length_cons,show k+(w.length+1)=k+1+w.length by omega]
    by_cases b : i=O
    · simp only [if_pos b]
      exact ih (by omega) (advance h p l e) (floor_le (Nat.le_trans (f_le _) l)) (phi_ne _)
    · simp only [if_neg b]
      exact ih (by omega) (floor_cut h p l) (floor_le l) (phi_ne _)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Zeck
