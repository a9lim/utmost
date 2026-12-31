/-!
# Left scans of #25

Words are nearest cell first. B starts on w and E starts in A on 1w.
On reaching the first unprocessed right cell, D has left word x
and C has left word 1x. The latter case stores x alone. Both scans
terminate by strong induction on the number of cells.
-/

namespace Decidability.M4N2.Heavy.H25

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)

inductive Phase where
  | b | e
  deriving DecidableEq, Repr

inductive Out where
  | stop
  | d (x : Word)
  | c (x : Word)
  deriving DecidableEq, Repr

open Phase Out

/-- Process the 1 waiting on the right. -/
def flip : Out → Out
  | stop => stop
  | d x => c x
  | c x => d (O :: I :: x)

inductive Scan : Phase → Word → Out → Prop where
  | nil : Scan b [] stop
  | zero : Scan b [O] stop
  | zz : Scan b [O,O] stop
  | zzz : Scan b (O :: O :: O :: w) stop
  | zi : Scan b (O :: I :: w) (d (I :: O :: w))
  | i : Scan b w r → Scan b (I :: w) (flip r)
  | cut : Scan e w stop → Scan b (O :: O :: I :: w) stop
  | zzc : Scan e w (c x) → Scan b (O :: O :: I :: w) (d (I :: O :: I :: x))
  | zzd : Scan e w (d x) → Scan e x r → Scan b (O :: O :: I :: w) (flip r)
  | halt : Scan b w stop → Scan e w stop
  | ed : Scan b w (d x) → Scan e w (d (I :: x))
  | ec : Scan b w (c x) → Scan e x r → Scan e w (flip r)

variable {q : Phase} {w x : Word} {r : Out}

/-- The length includes the leading 1 stripped from C returns. -/
def Fits (n : Nat) : Out → Prop
  | stop => True
  | d x => x.length = n
  | c x => x.length + 1 = n

theorem Fits.flip {n} (h : Fits n r) : Fits (n+1) (H25.flip r) := by
  cases r <;> simp only [Fits, H25.flip, List.length_cons] at * <;> first | trivial | omega

def width : Phase → Nat
  | b => 0
  | e => 1

theorem Scan.fits (h : Scan q w r) : Fits (w.length + width q) r := by
  induction h with
  | nil | zero | zz | zzz | cut | halt => trivial
  | zi => rfl
  | i _ ih => exact ih.flip
  | zzc _ ih =>
    simp only [Fits, width, List.length_cons] at *
    omega
  | zzd _ _ ih ig | ec _ _ ih ig =>
    have f := ig.flip
    simp only [Fits, width, Nat.add_zero] at ih
    simpa only [width, List.length_cons, Nat.add_zero, ih] using f
  | ed _ ih =>
    simp only [Fits, width, List.length_cons] at *
    omega

theorem bit (i : Fin 2) : i = O ∨ i = I := by
  exact (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

theorem scans (w : Word) : (∃ r, Scan b w r) ∧ (∃ r, Scan e w r) := by
  generalize he : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    have ih := fun z (h : List.length z < w.length) => prev _ (he ▸ h) z rfl
    have fst : ∃ r, Scan b w r := by
      match w with
      | [] => exact ⟨_, .nil⟩
      | i :: w =>
        rcases bit i with rfl | rfl
        · match w with
          | [] => exact ⟨_, .zero⟩
          | i :: w =>
            rcases bit i with rfl | rfl
            · match w with
              | [] => exact ⟨_, .zz⟩
              | i :: w =>
                rcases bit i with rfl | rfl
                · exact ⟨_, .zzz⟩
                obtain ⟨r, p⟩ := (ih w (by simp only [List.length_cons]; omega)).2
                cases r with
                | stop => exact ⟨_, .cut p⟩
                | c => exact ⟨_, .zzc p⟩
                | d x =>
                  have lx : x.length = w.length + 1 := p.fits
                  obtain ⟨_, a⟩ := (ih x (by simp only [List.length_cons]; omega)).2
                  exact ⟨_, .zzd p a⟩
            · exact ⟨_, .zi⟩
        · obtain ⟨_, p⟩ := (ih w (by simp only [List.length_cons]; omega)).1
          exact ⟨_, .i p⟩
    refine ⟨fst, ?_⟩
    obtain ⟨r, p⟩ := fst
    cases r with
    | stop => exact ⟨_, .halt p⟩
    | d => exact ⟨_, .ed p⟩
    | c x =>
      have lx : x.length + 1 = w.length := p.fits
      obtain ⟨_, a⟩ := (ih x (by omega)).2
      exact ⟨_, .ec p a⟩

end Decidability.M4N2.Heavy.H25
