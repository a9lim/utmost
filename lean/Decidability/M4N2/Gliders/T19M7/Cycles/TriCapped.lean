import Decidability.M4N2.Gliders.T19M7.Cycles.TriEdge

/-!
# Every fixed amount of pending work gives a decidable path test

Evaluate H+ only to the depth needed to obtain an answer below
the admissible score. This suffices even for paths going through
arbitrarily difficult arguments and even in the presence of loops.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Dependency

open W Result Joint Suffix Budget Tiles.Golden.TriPos

variable {x a b y z r : W} {v u : Tri.Result} {m n j k : Nat}

/-- A depth cutoff. Hit also means no data available within the cutoff. -/
def fuel : Nat → W → Tri.Result
 | 0, _ => hit
 | _+1, e => hit
 | _+1, t x => nextW (t (push x))
 | d+1, o x =>
   match fuel d x with
   | hit => hit
   | nextW u => nextW (push (push u))
   | exit u => fuel d (i u)
 | d+1, i x =>
   match fuel d x with
   | hit => hit
   | nextW u => turn (fuel d u)
   | exit u => nextW (i (push u))

theorem sound (d : fuel n x ≠ hit) : PCall x (fuel n x) := by
  induction n generalizing x with
  | zero => contradiction
  | succ n ih =>
    cases x with
    | e => contradiction
    | t x => exact .marker _
    | o x =>
      rw [fuel] at d ⊢
      cases h : fuel n x with
      | hit => rw [h] at d; contradiction
      | nextW v =>
        exact .zeroMore (show PCall x (nextW v) by
          rw [← h]; exact ih (by rw [h]; simp))
      | exit v =>
        rw [h] at d
        exact .zeroExit (show PCall x (exit v) by
          rw [← h]; exact ih (by rw [h]; simp)) (ih d)
    | i x =>
      rw [fuel] at d ⊢
      cases h : fuel n x with
      | hit => rw [h] at d; contradiction
      | nextW v =>
        rw [h] at d
        exact .oneMore (show PCall x (nextW v) by
          rw [← h]; exact ih (by rw [h]; simp))
          (ih (x := v) (by intro h'; change turn (fuel n v)≠hit at d; rw [h'] at d; contradiction))
      | exit v =>
        exact .oneExit (show PCall x (exit v) by
          rw [← h]; exact ih (by rw [h]; simp))

def extra : W → Nat
 | o _ => 1
 | _ => 0

theorem sufficient (p : PCall x v) (d : v≠hit)
    (l : 2*score v + extra x < n) : fuel n x = v := by
  induction p generalizing n with
  | endWord | zeroEnd | oneEnd => contradiction
  | marker => cases n with
    | zero => exfalso; omega
    | succ => rfl
  | @zeroMore x a h ih =>
    cases n with
    | zero => exfalso; omega
    | succ n =>
      have := growth a
      have := growth (push a)
      rw [fuel,ih (by simp)]
      · simp only [score,extra] at l ⊢
        split <;> omega
  | @oneExit x a h ih =>
    cases n with
    | zero => exfalso; omega
    | succ n =>
      have := growth a
      rw [fuel,ih (by simp)]
      · simp only [score,width,extra] at l ⊢
        split <;> omega
  | @zeroExit x a v h g ih ij =>
    cases n with
    | zero => exfalso; omega
    | succ n =>
      have r := call_score g d
      rw [fuel,ih (by simp)]
      · exact ij d (by simp only [extra] at l ⊢; omega)
      · simp only [score,width,extra] at l r ⊢
        split <;> omega
  | @oneMore x a v h g ih ij =>
    cases n with
    | zero => exfalso; omega
    | succ n =>
      have f : v≠hit := by rintro rfl; exact d rfl
      have r := call_score g f
      rw [turn_score f] at l
      rw [fuel,ih (by simp)]
      · exact congrArg turn (ij f (by simp only [extra] at l ⊢; split <;> omega))
      · simp only [score,extra] at l r ⊢
        split <;> omega

def limited (m : Nat) (x : W) := fuel (2*m+2) x

theorem ok (h : limited m x = v) (d : v≠hit) : PCall x v :=
  h ▸ sound (n := 2*m+2) (x := x) (by change limited m x ≠ hit; rw [h]; exact d)

theorem enough (g : PCall x v) (d : v≠hit) (b : score v ≤ m) : limited m x = v :=
  sufficient g d (by simp only [extra]; split <;> omega)

def moves (m : Nat) : W → List (Nat × W)
 | o x => (2,x) :: match limited m x with
    | exit u => [(0,i u)]
    | _ => []
 | i x => (2,x) :: match limited m x with
    | nextW u => [(1,u)]
    | _ => []
 | _ => []

theorem moves_sound (h : (j,y) ∈ moves m x) : Edge x j y := by
  cases x with
  | e | t => contradiction
  | o x =>
    rw [moves,List.mem_cons] at h
    rcases h with g|g
    · cases g; exact .zero _
    · split at g <;> try contradiction
      rename_i p
      rw [List.mem_singleton] at g
      cases g
      exact .laterO (ok p (by simp))
  | i x =>
    rw [moves,List.mem_cons] at h
    rcases h with g|g
    · cases g; exact .one _
    · split at g <;> try contradiction
      rename_i p
      rw [List.mem_singleton] at g
      cases g
      exact .laterI (ok p (by simp))

theorem moves_complete (g : Edge x j y) (l : width y ≤ m) :
    (j,y) ∈ moves m x := by
  cases g with
  | zero | one => exact List.mem_cons_self
  | laterO f =>
    rw [moves,enough f (by simp) (by rw [width] at l; rw [score]; omega)]
    simp
  | laterI f =>
    rw [moves,enough f (by simp) l]
    simp

def reach : Nat → W → Nat → W → Bool
 | 0, x, m, z => decide (x=z ∧ m=0)
 | n+1, x, m, z =>
   decide (x=z ∧ m=0) ||
     (moves (width z + m) x).any fun (j,y) =>
       decide (j ≤ m) && reach n y (m-j) z

theorem reach_sound (h : reach n x m z = true) : Path x m z := by
  induction n generalizing x m with
  | zero =>
    simp only [reach,decide_eq_true_eq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact .same _
  | succ n ih =>
    simp only [reach,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,
      Bool.and_eq_true] at h
    rcases h with ⟨rfl,rfl⟩|⟨⟨j,y⟩,a,f⟩
    · exact .same _
    · have l : j≤m ∧ reach n y (m-j) z = true := by simpa using f
      have q := Path.step (moves_sound a) (ih l.2)
      rwa [Nat.add_sub_of_le l.1] at q

theorem progress (g : Edge x m y) : extra y < 2*m + extra x := by
  cases g <;> simp only [extra] <;> first | omega | split <;> omega

theorem reach_complete (p : Path x m z) (h : 2*m + extra x ≤ n) :
    reach n x m z = true := by
  induction p generalizing n with
  | same => cases n <;> simp [reach]
  | @step x y z a b g p ih =>
    have l := progress g
    cases n with
    | zero => exfalso; omega
    | succ n =>
      simp only [reach,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true]
      have r : width y ≤ width z + (a+b) := by have := p.le; omega
      exact .inr ⟨(a,y),moves_complete g r,by simp [ih (n:=n) (by omega)]⟩

def check (x : W) (m : Nat) (z : W) := reach (2*m+1) x m z

theorem check_iff (x : W) (m : Nat) (z : W) : check x m z = true ↔ Path x m z :=
  ⟨reach_sound,fun p => reach_complete p (by simp only [extra]; split <;> omega)⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Dependency
