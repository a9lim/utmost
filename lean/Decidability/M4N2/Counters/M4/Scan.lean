/-!
# Right scans of M4 (#10)

A word lists the cells on the right, nearest first. Start in state C
on the first cell. A return to the left in A has right word 0x and
a return in B has right word 10x. Store just x. A stop means a halt
or entry into the checked closed set.

G is the special case of a scan on 10w. The three calls in the last
rule all have strictly shorter inputs than the outer scan.
-/

namespace Decidability.M4N2.Counters.M4

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev pair (x : Word) : Word := I :: O :: x
abbrev P (x : Word) : Word := O :: O :: pair x
abbrev V (x : Word) : Word := O :: pair x
abbrev U (x : Word) : Word := O :: O :: O :: x

inductive Out where
  | stop
  | a (x : Word)
  | b (x : Word)
  deriving DecidableEq, Repr

open Out

/-- Process the 1 waiting on the left. -/
def flip : Out → Out
  | stop => stop
  | a x => b x
  | b x => a (pair x)

inductive Scan : Word → Out → Prop where
  | nil : Scan [] stop
  | zero : Scan [O] stop
  | zz : Scan w r → Scan (O :: O :: w) (flip (flip r))
  | zi : Scan (O :: I :: w) (b w)
  | one : Scan [I] stop
  | ii : Scan (I :: I :: w) stop
  | empty : Scan (pair []) stop
  | i : Scan (pair (I :: w)) (a (O :: O :: w))
  | cut : Scan w stop → Scan (pair (O :: w)) stop
  | rb : Scan w (b x) → Scan (pair (O :: w)) (a (P x))
  | mid : Scan w (a x) → Scan (pair x) stop → Scan (pair (O :: w)) stop
  | ab : Scan w (a x) → Scan (pair x) (b y) → Scan (pair (O :: w)) (a (V y))
  | aa : Scan w (a x) → Scan (pair x) (a y) → Scan (pair y) r →
      Scan (pair (O :: w)) (flip r)

abbrev G (w : Word) (r : Out) := Scan (pair w) r

variable {w x : Word} {r : Out}

def Fits (n : Nat) : Out → Prop
  | stop => True
  | a x => x.length + 1 = n
  | b x => x.length + 2 = n

theorem Fits.flip {n} (p : Fits n r) : Fits (n+1) (M4.flip r) := by
  cases r <;> simp only [Fits, M4.flip, pair, List.length_cons] at * <;> first | trivial | omega

theorem Scan.fits (h : Scan w r) : Fits w.length r := by
  induction h with
  | nil | zero | one | ii | empty | cut | mid => trivial
  | zz _ ih => exact ih.flip.flip
  | zi | i => rfl
  | rb _ ih | ab _ _ ih ig =>
    simp only [Fits, P, V, pair, List.length_cons] at *
    omega
  | @aa w x y _ _ _ _ ih ig it =>
    have f := it.flip
    simp only [Fits, pair, List.length_cons] at ih ig
    simp only [pair, List.length_cons] at f ⊢
    rwa [show w.length = y.length by omega]

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

theorem scans (w : Word) : ∃ r, Scan w r := by
  generalize he : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    have ih := fun z (h : List.length z < w.length) => prev _ (he ▸ h) z rfl
    match w with
    | [] => exact ⟨_, .nil⟩
    | i :: w =>
      rcases bit i with rfl | rfl
      · match w with
        | [] => exact ⟨_, .zero⟩
        | i :: w =>
          rcases bit i with rfl | rfl
          · obtain ⟨_, p⟩ := ih w (by simp only [List.length_cons]; omega)
            exact ⟨_, .zz p⟩
          · exact ⟨_, .zi⟩
      · match w with
        | [] => exact ⟨_, .one⟩
        | i :: w =>
          rcases bit i with rfl | rfl
          · match w with
            | [] => exact ⟨_, .empty⟩
            | i :: w =>
              rcases bit i with rfl | rfl
              · obtain ⟨r, p⟩ := ih w (by simp only [List.length_cons]; omega)
                cases r with
                | stop => exact ⟨_, .cut p⟩
                | b => exact ⟨_, .rb p⟩
                | a x =>
                  have lx : x.length + 1 = w.length := p.fits
                  obtain ⟨s, t⟩ := ih (pair x) (by simp only [pair, List.length_cons]; omega)
                  cases s with
                  | stop => exact ⟨_, .mid p t⟩
                  | b => exact ⟨_, .ab p t⟩
                  | a y =>
                    have ly : y.length + 1 = x.length + 2 := t.fits
                    obtain ⟨_, v⟩ := ih (pair y) (by simp only [pair, List.length_cons]; omega)
                    exact ⟨_, .aa p t v⟩
              · exact ⟨_, .i⟩
          · exact ⟨_, .ii⟩

end Decidability.M4N2.Counters.M4
