import Decidability.M4N2.Narrow.N23.Rank
import Utmost.Sweep

/-!
# Scanning to the right, returning to the left

A scan starts in B immediately to the right of a blank. There are four
ways it can come back, named A through D after the return state. Each
has a fixed prefix to the right of the head. All these configurations
are functions of the left word still to be read, nearest cell first.

`T` and `U` put a 0 or a 1 on that word. Reading a symbol from a return
can itself start a new scan, in two forms called `E` and `H`.
-/

namespace Decidability.M4N2.Narrow.N23

open Utmost

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev Family := Word → Config 4 2
abbrev Settles (c : Config 4 2) := Rank.Reaches machine (Rank.settled machineClosed) c

theorem bit : ∀ i : Fin 2, i = O ∨ i = I := by decide

abbrev two (w : Word) : Word := I :: I :: w
abbrev three (w : Word) : Word := I :: two w
abbrev t (w : Word) : Word := two (O :: I :: w)
abbrev a (w : Word) : Word := I :: t w
abbrev d (w : Word) : Word := I :: a w
abbrev b (w : Word) : Word := I :: d w

def A (v l : Word) : Config 4 2 := .running 0 (Tape.atL l (a v))
def B (v l : Word) : Config 4 2 := .running 1 (Tape.atL l (O :: I :: v))
def C (v l : Word) : Config 4 2 := .running 2 (Tape.atL l (I :: O :: I :: v))
def D (v l : Word) : Config 4 2 := .running 3 (Tape.atL l (t v))

def T (f : Family) : Family := fun l => f (O :: l)
def U (f : Family) : Family := fun l => f (I :: l)
def R (f : Family) : Family := T (U f)

def F (w l : Word) : Config 4 2 := .running 1 (Tape.atR (O :: l) w)
def P (w : Word) := F (I :: w)
def E (w : Word) := U (U (P w))
def H (w : Word) := T (E w)
def G (w : Word) := E (a w)

def Stops (f : Family) : Prop := ∀ l, Settles (f l)
def To (f g : Family) : Prop := ∀ l, Reaches machine (f l) (g l)
infix:55 " ⟹ " => To

variable {f g h : Family} {v w : Word}

theorem To.refl (f) : f ⟹ f := fun _ => ⟨0, rfl⟩
theorem To.trans (r : f ⟹ g) (s : g ⟹ h) : f ⟹ h := fun l => (r l).trans (s l)
theorem To.stop (r : f ⟹ g) (s : Stops g) : Stops f :=
  fun l => Rank.reaches_of_reaches (r l) (s l)

theorem To.T (r : f ⟹ g) : T f ⟹ T g := fun l => r (O :: l)
theorem To.U (r : f ⟹ g) : U f ⟹ U g := fun l => r (I :: l)
theorem To.R (r : f ⟹ g) : R f ⟹ R g := r.U.T

theorem Stops.T (s : Stops f) : Stops (T f) := fun l => s (O :: l)
theorem Stops.U (s : Stops f) : Stops (U f) := fun l => s (I :: l)
theorem Stops.R (s : Stops f) : Stops (R f) := s.U.T

theorem hwf : machineClosed.wellFormed 2 = true := Mitm.wellFormed_of_check machineClosed_check

theorem classL_lt (l : Word) : machineClosed.classL l < 12 := by
  obtain ⟨hl, _, hd, _⟩ := machineClosed.wellFormed_spec 2 hwf
  exact machineClosed.classL_lt hl hd l

theorem F_nil : Stops (F []) := by
  have closed : ∀ i : Fin 12, machineClosed.nonhalt
      (machineClosed.dL i.val 0) 1 0 0 = true := by decide +kernel
  exact fun l => ⟨0, closed ⟨_, classL_lt l⟩⟩

theorem H_nil : Stops (H []) := by
  have closed : ∀ i : Fin 12, machineClosed.nonhalt (machineClosed.dL (machineClosed.dL
      (machineClosed.dL (machineClosed.dL i.val 0) 1) 1) 0) 1 1 0 = true := by decide +kernel
  exact fun l => ⟨0, closed ⟨_, classL_lt l⟩⟩

theorem F_last : P [] ⟹ C [] := fun l => ⟨4, by cases l <;> rfl⟩
theorem F_turn (w) : P (O :: w) ⟹ C w := fun l => ⟨4, by cases l <;> rfl⟩
theorem F_pair (w) : F (two w) ⟹ R (F w) := fun _ => ⟨2, by cases w <;> rfl⟩
theorem F_zero (w) : F (O :: w) ⟹ U (F w) := fun _ => ⟨3, by cases w <;> rfl⟩

theorem T_A (v) : Stops (T (A v)) := fun _ => ⟨1, rfl⟩
theorem T_B (v) : T (B v) ⟹ C v := fun l => ⟨1, by cases l <;> rfl⟩
theorem T_C (v) : T (C v) ⟹ E v := fun _ => ⟨5, rfl⟩
theorem T_D (v) : T (D v) ⟹ A v := fun l => ⟨1, by cases l <;> rfl⟩
theorem U_A (v) : U (A v) ⟹ B (t v) := fun l => ⟨1, by cases l <;> rfl⟩
theorem U_B (v) : U (B v) ⟹ B (I :: v) := fun l => ⟨3, by cases l <;> rfl⟩
theorem U_C (v) : U (C v) ⟹ D v := fun l => ⟨1, by cases l <;> rfl⟩
theorem U_D (v) : U (D v) ⟹ H v := fun _ => ⟨6, rfl⟩

theorem R_A (v) : R (A v) ⟹ C (t v) := (U_A v).T.trans (T_B _)
theorem R_B (v) : R (B v) ⟹ C (I :: v) := (U_B v).T.trans (T_B _)
theorem R_C (v) : R (C v) ⟹ A v := (U_C v).T.trans (T_D _)


/-! ## The returns used by the nested scans -/

theorem To.E_A (r : P w ⟹ A v) : E w ⟹ B (a v) :=
  (r.U.trans (U_A _)).U.trans (U_B _)

theorem To.E_C (r : P w ⟹ C v) : E w ⟹ H v :=
  (r.U.trans (U_C _)).U.trans (U_D _)

theorem To.H_A (r : P w ⟹ A v) : H w ⟹ C (a v) :=
  r.E_A.T.trans (T_B _)

theorem F_t (v) : F (t v) ⟹ H v := (F_pair _).trans (F_zero _).R
theorem P_t (v) : P (t v) ⟹ A (I :: v) :=
  (F_pair _).trans ((F_turn _).R.trans (R_C _))
theorem P_a (v) : P (a v) ⟹ R (H v) := (F_pair _).trans (F_t _).R
theorem P_b (v) : P (b v) ⟹ R (R (H v)) := (F_pair _).trans (P_a _).R
theorem P_d (v) : P (d v) ⟹ C (t (I :: v)) :=
  (F_pair _).trans ((P_t _).R.trans (R_A _))

theorem H_zero (v) : H (O :: v) ⟹ T (H v) := (F_turn _).E_C.T
theorem H_t (v) : H (t v) ⟹ C (a (I :: v)) := (P_t _).H_A
theorem H_d (v) : H (d v) ⟹ G (two v) :=
  ((P_d _).E_C.trans (H_t _)).T.trans (T_C _)

theorem To.G_C (r : H w ⟹ C v) : G w ⟹ B (a v) :=
  ((P_a _).trans (r.R.trans (R_C _))).E_A

theorem To.G_B (r : H w ⟹ B (a v)) : G w ⟹ G (two v) :=
  ((P_a _).trans (r.R.trans (R_B _))).E_C.trans (H_d _)

theorem Stops.G (s : Stops (H w)) : Stops (G w) := ((P_a _).stop s.R).U.U
theorem Stops.E_b (s : Stops (H w)) : Stops (E (b w)) := ((P_b _).stop s.R.R).U.U

theorem To.E_b_C (r : H w ⟹ C v) : E (b w) ⟹ C (a (I :: v)) :=
  ((P_b _).trans ((r.R.trans (R_C _)).R.trans (R_A _))).E_C.trans (H_t _)

theorem To.E_b_B (r : H w ⟹ B (a v)) : E (b w) ⟹ B (a (d v)) :=
  ((P_b _).trans ((r.R.trans (R_B _)).R.trans (R_C _))).E_A

theorem To.H_b_C (r : H w ⟹ C v) : H (b w) ⟹ G (I :: v) :=
  r.E_b_C.T.trans (T_C _)

theorem To.H_b_B (r : H w ⟹ B (a v)) : H (b w) ⟹ C (a (d v)) :=
  r.E_b_B.T.trans (T_B _)

end Decidability.M4N2.Narrow.N23
