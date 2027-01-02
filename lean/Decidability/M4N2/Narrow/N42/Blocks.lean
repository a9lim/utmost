import Decidability.M4N2.Narrow.N42.Digits

/-!
# A family with arbitrarily many restarts of #42
-/

namespace Decidability.M4N2.Narrow.N42

open Tag

abbrev A (w : Word) := I :: I :: w
abbrev G (w : Word) := Z (T w)
abbrev L (w : Word) := I :: G w

theorem pair (x) : Read (A x) d (L x) := .one .hit .bd

variable {x y : Word}

/-- A successful B return after four zeros flips each preceding
block 11 to 0000 and each preceding 0000 to 11. -/
theorem flipA (g : Read (Q x) b y) : Read (Q (A x)) b (Q y) :=
  .fill (.twice (pair _) (.one g .bd) .dc)

theorem flipQ (g : Read (Q x) b y) : Read (Q (Q x)) b (A y) :=
  .pass (.pass g)

def blocks : List Bool → Word → Word
  | [], x => x
  | true :: s, x => A (blocks s x)
  | false :: s, x => Q (blocks s x)

theorem flip (s : List Bool) (g : Read (Q x) b y) :
    Read (Q (blocks s x)) b (blocks (s.map Bool.not) y) := by
  induction s with
  | nil => exact g
  | cons i s ih =>
    cases i
    · exact flipQ ih
    · exact flipA ih

theorem emit (s : List Bool) (x : Word) :
    Read (Q (blocks s (G (I :: x)))) b
      (blocks (s.map Bool.not ++ [true,true]) (G x)) := by
  have e : ∀ t : List Bool, blocks (t ++ [true,true]) (G x) = blocks t (A (A (G x))) := by
    intro t
    induction t with
    | nil => rfl
    | cons i t ih => cases i <;> simp only [List.cons_append,blocks,ih]
  rw [e]
  exact flip s (.pass (.pass (.pass .hit)))

def Visits : Nat → Word → Prop
  | 0, _ => True
  | n + 1, w => ∃ v, Step v w ∧ Visits n v

theorem Visits.more {n} (g : Step y x) (h : Visits n y) : Visits n x := by
  induction n generalizing x y with
  | zero => trivial
  | succ n ih =>
    obtain ⟨z,f,l⟩ := h
    exact ⟨y,g,ih f l⟩

theorem many (n) (s : List Bool) (u : s ≠ []) (x) :
    Visits n (blocks s (G (List.replicate n I ++ x))) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    cases s with
    | nil => contradiction
    | cons i s =>
      rw [List.replicate_succ,List.cons_append]
      have g := emit s (List.replicate n I ++ x)
      have h := ih (s.map Bool.not ++ [true,true]) (by simp)
      cases i with
      | false => exact ⟨_,.b g,h⟩
      | true => exact ⟨_,.d (pair _),h.more (.d (.one g .bd))⟩

theorem unbounded (n) : ∃ w, Visits n w :=
  ⟨_,many n [false] (by decide) []⟩

end Decidability.M4N2.Narrow.N42
