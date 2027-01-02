import Decidability.M4N2.Gliders.T19M7.Tiles.T19GoldTape

/-!
# Every orbit matters

The previous reduction starts at 4 and reads a finite bit program
before iterating G. For any natural n we can instead construct a
program that asks whether the orbit of n reaches 0.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg

open Utmost Tiles Tiles.Golden
variable {n m k : Nat}

theorem partition (p : 0 < n) :
    (∃ j, n = Golden.A j) ∨ ∃ j, n = Golden.B j := by
  obtain ⟨x,rfl⟩ := cover n
  cases x with
  | nil => exact False.elim (Nat.lt_irrefl 0 p)
  | cons i x =>
    rcases bitRP i with rfl | rfl
    · exact .inl ⟨_,VR x⟩
    · exact .inr ⟨_,VP x⟩

def prev (n : Nat) := phi n-n+1

theorem predecessor (n : Nat) (p : 3 < n) :
    phi (prev n) = n ∨ (phi (prev n) = n+1 ∧ ¬Nested (n+1)) := by
  rcases partition (show 0 < n by omega) with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · have g := phi_A k
    unfold Golden.B at g
    have d : prev (Golden.A k) = k+1 := by unfold prev; omega
    rw [d]; exact .inl rfl
  · have g := phi_B k
    rw [AB] at g
    have d : prev (Golden.B k) = Golden.A k+1 := by unfold prev; omega
    rw [d,phi_next,AA]
    exact .inr ⟨rfl,by rw [← AA]; exact simpleAA _⟩

theorem prev_size (p : 3 < n) : 3 ≤ prev n ∧ prev n < n := by
  have t := stronger n
  have c : phi (prev n) ≤ n+1 := by
    rcases predecessor n p with h|⟨h,_⟩ <;> omega
  constructor
  · unfold prev; omega
  · apply Nat.lt_of_not_ge
    intro g
    have := phi_le g
    omega

def digit (n : Nat) : Fin 2 := if phi (prev n) = n then I else O

def encode (n : Nat) : Word :=
  if _ : n ≤ 3 then [] else encode (prev n) ++ [digit n]
termination_by n
decreasing_by exact (prev_size (by omega)).2

theorem read_append (n : Nat) (x y : Word) :
    read n (x ++ y) = read (read n x) y := by
  induction x generalizing n with
  | nil => rfl
  | cons i x ih => rw [List.cons_append,read,read,ih]

theorem encode_ok (n : Nat) (p : 3 ≤ n) : read 4 (encode n) = phi n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [encode]
    by_cases h : n ≤ 3
    · rw [dif_pos h,show n = 3 by omega,phi_three]; rfl
    have g := prev_size (show 3 < n by omega)
    rw [dif_neg h,read_append,ih _ g.2 g.1,digit]
    rcases predecessor n (by omega) with a | ⟨a,b⟩
    · rw [if_pos a,a]; rfl
    · rw [if_neg (by omega),a]
      change phi (f (n+1)) = phi n
      rw [simple (by omega) b,Nat.add_sub_cancel]

theorem fixed_three : G 3 = 3 := by
  have h : ¬Nested 3 := by
    have q : Golden.A (Golden.A 0) = 3 := by rw [AA]; unfold Golden.B; rw [A0]
    rw [← q]; exact simpleAA _
  rw [G,simple (by decide) h]
  exact phi_two

theorem misses : ¬Hits 3 := by
  rintro ⟨k,g⟩
  induction k with
  | zero => contradiction
  | succ k ih => rw [path,fixed_three] at g; exact ih g

def reduceOrbit (test : Word → Bool) (n : Nat) : Bool :=
  if f n = 0 then true else if f n = 2 then false else test (encode (f n))

theorem of_checks {test} (p : Live.Checks test) : Oracle (reduceOrbit test) := by
  intro n
  rw [hit_iff,G,reduceOrbit]
  rcases f_bound n with h|⟨h,_⟩
  · rw [if_pos h,h,phi_zero]; exact iff_of_true rfl reached
  rw [if_neg (show f n ≠ 0 by omega)]
  by_cases e : f n = 2
  · rw [if_pos e,e,phi_two]; exact iff_of_false (by decide) misses
  rw [if_neg e,p,success,encode_ok _ (by omega)]

theorem oracle_of_decided {d} (p : MachineDecidedBy Live.T19Machine d) :
    Oracle (reduceOrbit (Live.fromMachine d)) :=
  of_checks (Live.checks_of_decided p)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg
