/-!
# Left scans of #65

A scan starts in A with the left word nearest first. Every return
to the unprocessed right half in D leaves a word starting with 10.
A return in B leaves 110 or 010, and C leaves a 0 followed by one
of the B shapes. Keep these prefixes in the type of the result.
-/

namespace Decidability.M4N2.Narrow.N65

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev P (w : Word) : Word := I :: O :: w
abbrev Z (w : Word) : Word := I :: I :: w
abbrev R (w : Word) : Word := Z (O :: w)
abbrev S (w : Word) : Word := O :: P w
abbrev T (w : Word) : Word := S (O :: w)

inductive Block where
  | r (x : Word)
  | s (x : Word)
  deriving DecidableEq, Repr

def Block.word : Block → Word
  | .r x => R x
  | .s x => S x

inductive Out where
  | stop
  | b (v : Block)
  | c (v : Block)
  | d (x : Word)
  deriving DecidableEq, Repr

open Out Block

/-- Process the extra 1 on a return to the right. -/
def one : Out → Out
  | stop | c _ => stop
  | b v => c v
  | d x => b (.s x)

inductive Scan : Word → Out → Prop where
  | nil : Scan [] stop
  | single : Scan [I] stop
  | zz : Scan (Z w) (d w)
  | end0 : Scan w stop → Scan (O :: w) stop
  | d0 : Scan w (d x) → Scan (O :: w) (b (.r x))
  | c0 : Scan w (c v) → Scan (O :: w) (d v.word)
  | b0 : Scan w (b v) → Scan v.word u → Scan (O :: w) (one u)
  | pend : Scan w stop → Scan (P w) stop
  | pc : Scan w (c v) → Scan (P w) stop
  | pb : Scan w (b v) → Scan (P w) (d v.word)
  | pd : Scan w (d x) → Scan (S x) u → Scan (P w) (one u)

/-- Binary value with a sentinel 1 and the nearest bit least significant. -/
def val : Word → Nat
  | [] => 1
  | i :: w => i.val + 2 * val w

def Bounds (w x : Word) : Prop := val x < val w ∧ x.length = w.length

def Out.bound (w : Word) : Out → Prop
  | stop => True
  | b v => Bounds w v.word
  | c v => Bounds w (O :: v.word)
  | d x => Bounds w (P x)

variable {w x y : Word} {u t : Out} {v : Block}

theorem Scan.bound (p : Scan w u) : u.bound w := by
  induction p with
  | nil | single | end0 | pend | pc => trivial
  | zz =>
    simp only [Out.bound, Bounds, val, List.length_cons, O, I, Fin.val_zero, Fin.val_one]
    exact ⟨by omega, trivial⟩
  | d0 _ h | c0 _ h | pb _ h =>
    simp only [Out.bound, Block.word, Bounds, val, List.length_cons, O, I, Fin.val_zero, Fin.val_one] at *
    exact ⟨by omega, by omega⟩
  | @b0 _ _ t _ _ h g | @pd _ _ t _ _ h g =>
    cases t <;>
      simp only [Out.bound, one, Block.word, Bounds, val, List.length_cons, O, I,
        Fin.val_zero, Fin.val_one] at * <;>
      first | trivial | exact ⟨by omega, by omega⟩

theorem Scan.b_len (p : Scan w (b v)) : v.word.length = w.length :=
  (show Bounds w v.word from p.bound).2

theorem Scan.d_len (p : Scan w (d x)) : x.length + 2 = w.length :=
  (show Bounds w (P x) from p.bound).2

theorem Scan.c_len (p : Scan w (c v)) : v.word.length + 1 = w.length :=
  (show Bounds w (O :: v.word) from p.bound).2

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

theorem val_pos (w) : 0 < val w := by
  induction w with
  | nil => exact Nat.zero_lt_one
  | cons i w ih => rw [val]; omega

theorem scans (w) : ∃ t, Scan w t := by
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
        obtain ⟨t, p⟩ := ih w l
        cases t with
        | stop => exact ⟨_, .end0 p⟩
        | d => exact ⟨_, .d0 p⟩
        | c => exact ⟨_, .c0 p⟩
        | b v =>
          have a := (show Bounds w v.word from p.bound).1
          obtain ⟨_, g⟩ := ih v.word (Nat.lt_trans a l)
          exact ⟨_, .b0 p g⟩
      · match w with
        | [] => exact ⟨_, .single⟩
        | i :: w =>
          rcases bit i with rfl | rfl
          · obtain ⟨t, p⟩ := ih w (by change val w < 1 + 2 * (0 + 2 * val w); omega)
            cases t with
            | stop => exact ⟨_, .pend p⟩
            | c => exact ⟨_, .pc p⟩
            | b => exact ⟨_, .pb p⟩
            | d x =>
              have a := (show Bounds w (P x) from p.bound).1
              obtain ⟨_, g⟩ := ih (S x) (by
                change 0 + 2 * val (P x) < 1 + 2 * (0 + 2 * val w)
                omega)
              exact ⟨_, .pd p g⟩
          · exact ⟨_, .zz⟩

theorem Scan.unique (p : Scan w u) (q : Scan w t) : u = t := by
  induction p generalizing t with
  | nil | single | zz => cases q <;> rfl
  | end0 _ ih | d0 _ ih | c0 _ ih =>
    cases q with
    | end0 a | d0 a | c0 a | b0 a _ => cases ih a <;> rfl
  | b0 _ _ ih ig =>
    cases q with
    | end0 a | d0 a | c0 a => cases ih a
    | b0 a g => cases ih a; rw [ig g]
  | pend _ ih | pc _ ih | pb _ ih =>
    cases q with
    | pend a | pb a | pc a | pd a _ => cases ih a <;> rfl
  | pd _ _ ih ig =>
    cases q with
    | pend a | pc a | pb a => cases ih a
    | pd a g => cases ih a; rw [ig g]

end Decidability.M4N2.Narrow.N65
