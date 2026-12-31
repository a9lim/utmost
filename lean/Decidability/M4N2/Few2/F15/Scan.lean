import Decidability.M4N2.Few2.F15
import Utmost.Sweep

/-!
# Left scans of #15

The word on the left is nearest cell first. G starts on its first
cell in C. A scan can stop, or leave to the right in D or C.
In the latter case the first three cells written are 111.

The blocks a = 110 and b = 111 each move the head three cells left.
Block a leaves three blanks. Block b leaves 100, a continuation
which retries the scan if it returns in C. Keep track of how many
times this happens. Each retry adds two ones to the result.
-/

namespace Decidability.M4N2.Few2.F15

open Utmost

abbrev Word := List (Fin 2)
abbrev one (w : Word) := I :: w
abbrev two (w : Word) := I :: I :: w
abbrev a (w : Word) := I :: I :: O :: w
abbrev b (w : Word) := I :: I :: I :: w

def block : Nat → Word → Word
  | 0, w => a w
  | k+1, w => two (block k w)

abbrev Family := Word → Config 4 2
def G (w r : Word) : Config 4 2 := .running sC (Tape.atL w r)
def D (w r : Word) : Config 4 2 := .running 3 (Tape.atR w r)
def C (w r : Word) : Config 4 2 := .running sC (Tape.atR (b w) r)

def pad (f : Family) : Family := fun r => f (O :: O :: r)
def retry (f : Family) : Family := fun r => f (I :: O :: O :: r)
def zeros3 (f : Family) : Family := fun r => f (O :: O :: O :: r)

def To (f g : Family) : Prop := ∀ r, Reaches machine (f r) (g r)
def Stops (f : Family) : Prop := ∀ r, Settles (f r)

scoped infix:55 " ⟹ " => To

variable {f g h : Family} {w x y : Word} {k j : Nat}

theorem To.trans (t : f ⟹ g) (u : g ⟹ h) : f ⟹ h := fun _ => (t _).trans (u _)
theorem To.stop (t : f ⟹ g) (s : Stops g) : Stops f :=
  fun _ => Rank.reaches_of_reaches (t _) (s _)
theorem To.pad (t : f ⟹ g) : pad f ⟹ pad g := fun _ => t _
theorem To.retry (t : f ⟹ g) : retry f ⟹ retry g := fun _ => t _
theorem To.zeros3 (t : f ⟹ g) : zeros3 f ⟹ zeros3 g := fun _ => t _
theorem Stops.pad (s : Stops f) : Stops (pad f) := fun _ => s _
theorem Stops.retry (s : Stops f) : Stops (retry f) := fun _ => s _
theorem Stops.zeros3 (s : Stops f) : Stops (zeros3 f) := fun _ => s _

theorem g_nil : G [] ⟹ D [I] := fun r => ⟨1, by cases r <;> rfl⟩
theorem g_zero (w) : G (O :: w) ⟹ D (one w) := fun r => ⟨1, by cases r <;> rfl⟩
theorem g_one : Stops (G [I]) := fun _ => ⟨2, rfl⟩
theorem g_ten (w) : Stops (G (I :: O :: w)) := fun _ => ⟨2, rfl⟩
theorem g_two : G [I,I] ⟹ C [I] := fun r => ⟨7, by cases r <;> rfl⟩

theorem g_a (w) : G (a w) ⟹ zeros3 (G w) := fun _ => ⟨3, by cases w <;> rfl⟩
theorem g_b (w) : G (b w) ⟹ retry (G w) := fun _ => ⟨3, by cases w <;> rfl⟩
theorem zeros_D (x) : zeros3 (D x) ⟹ C x := fun r => ⟨3, by cases r <;> rfl⟩
theorem zeros_C (x) : zeros3 (C x) ⟹ D (b (b x)) := fun r => ⟨3, by cases r <;> rfl⟩
theorem retry_D (x) : retry (D x) ⟹ D (a x) := fun r => ⟨3, by cases r <;> rfl⟩
theorem retry_C (x) : retry (C x) ⟹ pad (retry (G (one x))) := fun _ => ⟨3, rfl⟩
theorem pad_D (x) : pad (D x) ⟹ D (two x) := fun r => ⟨2, by cases r <;> rfl⟩

theorem To.aD (r : G w ⟹ D x) : G (a w) ⟹ C x :=
  (g_a w).trans (r.zeros3.trans (zeros_D x))
theorem To.aC (r : G w ⟹ C x) : G (a w) ⟹ D (b (b x)) :=
  (g_a w).trans (r.zeros3.trans (zeros_C x))

theorem retry_two : Stops (retry (G [I, I])) := by
  intro r
  have closed : ∀ i : Fin 12, machineClosed.nonhalt (machineClosed.classL [I]) 2 1
      (machineClosed.dR (machineClosed.dR (machineClosed.dR i.val 0) 0) 1) = true := by
    decide +kernel
  obtain ⟨_, hr, _, hd, _⟩ := machineClosed.wellFormed_spec 2 hwf
  exact ⟨0, closed ⟨_, machineClosed.classR_lt hr hd r⟩⟩

/-- Either a direct halt or escape, or a return in C whose retry stops. -/
inductive End (w : Word) : Prop where
  | stop : Stops (G w) → End w
  | back {x : Word} : G w ⟹ C x → Stops (retry (G (one x))) → End w

/-- Count retries on the continuation 100. -/
inductive Pass (w : Word) : Nat → Word → Prop where
  | direct {x : Word} : G w ⟹ D x → Pass w 0 x
  | again {x y : Word} {k : Nat} : G w ⟹ C x → retry (G (one x)) ⟹ D (block k y) → Pass w (k+1) y

theorem End.stops (s : End w) : Stops (retry (G w)) := by
  cases s with
  | stop s => exact s.retry
  | back r s => exact r.retry.stop ((retry_C _).stop s.pad)

theorem Pass.run (t : Pass w k x) : retry (G w) ⟹ D (block k x) := by
  cases t with
  | direct r => exact r.retry.trans (retry_D _)
  | again r u => exact r.retry.trans ((retry_C _).trans (u.pad.trans (pad_D _)))

theorem End.b_stop (s : End w) : Stops (G (b w)) := (g_b w).stop s.stops
theorem Pass.b_ret (t : Pass w k x) : G (b w) ⟹ D (block k x) := (g_b w).trans t.run

end Decidability.M4N2.Few2.F15
