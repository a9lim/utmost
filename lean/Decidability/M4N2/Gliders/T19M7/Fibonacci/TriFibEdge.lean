import Decidability.M4N2.Gliders.T19M7.Fibonacci.TriFibDrop

/-!
# The exceptional reflected input 1

At even indices the reflected evaluation hits. At odd indices it
takes a simple step. Thus two adjacent tests rule out this input.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Zeck

open Depth Tiles.Golden
variable {n m k j i d b a r s t u v x y z : Nat}

theorem lower3 (h : 2<fib k) : 3≤k := by
  by_cases t : k≤2
  · have := fib_le t; change fib k≤2 at this; omega
  omega

theorem lower2 (h : 1<fib k) : 2≤k := by
  by_cases t : k≤1
  · have := fib_le t; change fib k≤1 at this; omega
  omega

theorem sep2 (h : 2≤k) : 2≤fib k := fib_le h

theorem sep3 (h : 3≤k) : 3≤fib k := fib_le h

theorem phi_left (l : 2≤k) : phi (fib k-1)+2=fib (k+1) := by
  have t := sep2 l
  have d := reflect (x:=fib k-1) (y:=1) (k:=k) (by omega) (by decide) (by omega)
  rw [phi_one] at d; omega

theorem phi_right (l : 1≤k) : phi (fib k+1)=fib (k+1)+1 := by
  have t := sep2 (show 2≤k+1 by omega)
  rw [translate (by decide) (by omega),phi_one]

theorem center_simple (l : 2≤k) : fall (fib k)=fib k-1 := by
  apply simple_map (sep2 l)
  have := phi_left l
  unfold Nested Z
  rw [phi_right (by omega)]
  omega

theorem phi_two_left (l : 3≤k) : phi (fib k-2)+4=fib (k+1) := by
  have t := sep3 l
  have d := reflect (x:=fib k-2) (y:=2) (k:=k) (by omega) (by decide) (by omega)
  rw [phi_two] at d; omega

theorem at_edge (l : 3≤k) : Nested (fib k-1) ↔ k%2=0 := by
  have := sep3 l
  unfold Nested Z
  rw [show fib k-1+1=fib k by omega,show fib k-1-1=fib k-2 by omega]
  have := phi_two_left l
  have := center k
  constructor <;> omega

theorem edge_hit (l : 2≤k) (a : k%2=0) : fall (fib k-1)=0 := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    by_cases v : k=2
    · subst k; exact fall_one
    obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
    have x : 2≤j := by omega
    have d := fib_le (show 4≤j+2 by omega)
    change 5≤fib (j+2) at d
    have b : fib (j+2)=fib j+fib (j+1) := fib.eq_3 _
    have c : fib (j+2+1)=fib (j+1)+fib (j+2) := fib.eq_3 _
    have y := phi_left l
    have g := (at_edge (show 3≤j+2 by omega)).mpr a
    rw [nested_map (by omega) g,
        show 2*(fib (j+2)-1)-phi (fib (j+2)-1)=fib j by omega,
        center_simple x]
    change goto (phi (fall (fib j-1)))=_
    rw [ih j (by omega) x (by omega),phi_zero,goto_zero]

theorem edge_odd (l : 3≤k) (a : k%2=1) : fall (fib k-1)=fib k-2 := by
  have := sep3 l
  rw [simple_map (by omega) (show ¬Nested (fib k-1) from fun e => by
    have := (at_edge l).mp e; omega)]
  omega

theorem edge_pair (l : 1<fib k) : fall (fib k-1)=0 ∨ fall (fib (k+1)-1)=0 := by
  have := lower2 l
  by_cases a : k%2=0
  · exact .inl (edge_hit (by omega) a)
  exact .inr (edge_hit (by omega) (by omega))

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Zeck
