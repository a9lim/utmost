/-!
# Left scans of #26

Start on the left word in A, with the nearest cell first. On the first
return to the unprocessed right half, record the state and the whole
left word. A single scan decreases the binary value with a
leading sentinel 1 and the nearest bit least significant. A return does not change the length.
-/

namespace Decidability.M4N2.Narrow.N26

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev P (w : Word) : Word := I :: O :: w
abbrev Z (w : Word) : Word := I :: I :: w
abbrev R (w : Word) : Word := Z (O :: w)

inductive Out where
  | stop
  | b (x : Word)
  | c (x : Word)
  | d (x : Word)
  deriving DecidableEq, Repr

open Out

/-- Process the extra 1 on a return to the right. -/
def one : Out → Out
  | stop | c _ => stop
  | b x => c (O :: x)
  | d x => d (O :: x)

/-- A 10 block interchanges B and D. -/
def pair : Out → Out
  | stop | c _ => stop
  | b x => d (P x)
  | d x => b (P x)

inductive Scan : Word → Out → Prop where
  | nil : Scan [] stop
  | single : Scan [I] stop
  | zz : Scan (Z w) (d (P w))
  | p : Scan w r → Scan (P w) (pair r)
  | end0 : Scan w stop → Scan (O :: w) stop
  | d0 : Scan w (d x) → Scan (O :: w) (b (I :: x))
  | c0 : Scan w (c x) → Scan (O :: w) (d (I :: x))
  | b0 : Scan w (b x) → Scan x r → Scan (O :: w) (one r)

def val : Word → Nat
  | [] => 1
  | i :: w => i.val + 2 * val w

def Falls (n : Nat) : Out → Prop
  | stop => True
  | b x | c x | d x => val x < n

variable {w x y : Word} {r s : Out}

theorem Scan.falls (h : Scan w r) : Falls (val w) r := by
  induction h with
  | nil | single | end0 => trivial
  | zz =>
    simp only [Falls, I, O, val, Fin.val_zero, Fin.val_one]
    omega
  | d0 _ ih | c0 _ ih =>
    simp only [Falls, I, O, val, Fin.val_zero, Fin.val_one] at *
    omega
  | @p _ r _ ih =>
    cases r <;> simp only [Falls, pair, P, I, O, val, Fin.val_zero, Fin.val_one] at * <;>
      first | trivial | omega
  | @b0 _ _ r _ _ ih ig =>
    cases r <;> simp only [Falls, one, O, val, Fin.val_zero] at * <;> first | trivial | omega

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

theorem val_pos (w) : 0 < val w := by
  induction w with
  | nil => exact Nat.zero_lt_one
  | cons i w ih => rw [val]; omega

theorem scans (w) : ∃ r, Scan w r := by
  generalize he : val w = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    have ih := fun z (h : val z < val w) => prev _ (he ▸ h) z rfl
    match w with
    | [] => exact ⟨_, .nil⟩
    | i :: w =>
      rcases bit i with rfl | rfl
      · have l : val w < val (O :: w) := by
          have := val_pos w
          change val w < 0 + 2 * val w
          omega
        obtain ⟨r, p⟩ := ih w l
        cases r with
        | stop => exact ⟨_, .end0 p⟩
        | d => exact ⟨_, .d0 p⟩
        | c => exact ⟨_, .c0 p⟩
        | b x =>
          obtain ⟨_, t⟩ := ih x (Nat.lt_trans (show val x < val w from p.falls) l)
          exact ⟨_, .b0 p t⟩
      · match w with
        | [] => exact ⟨_, .single⟩
        | i :: w =>
          rcases bit i with rfl | rfl
          · obtain ⟨_, p⟩ := ih w (by change val w < 1 + 2 * (0 + 2 * val w); omega)
            exact ⟨_, .p p⟩
          · exact ⟨_, .zz⟩

theorem Scan.unique (p : Scan w r) (q : Scan w s) : r = s := by
  induction p generalizing s with
  | nil | single | zz => cases q <;> rfl
  | p _ ih => cases q with | p a => rw [ih a]
  | end0 _ ih | d0 _ ih | c0 _ ih =>
    cases q with
    | end0 a | d0 a | c0 a | b0 a _ => cases ih a <;> rfl
  | b0 _ _ ih ig =>
    cases q with
    | end0 a | d0 a | c0 a => cases ih a
    | b0 a b => cases ih a; rw [ig b]

end Decidability.M4N2.Narrow.N26
