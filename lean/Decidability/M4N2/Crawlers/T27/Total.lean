import Decidability.M4N2.Crawlers.T27.Scan

/-!
# Closing the two return languages

Ready e r covers the C and D returns above the unexamined suffix e.
The U and V lemmas lift it through every pending stack. The same
scan theorem with U L pending proves the restart at the right end.
-/

namespace Decidability.M4N2.Crawlers.T27

open Utmost

structure Ready (e r : Word) : Prop where
  first : Settles (C (I :: e) r)
  second : Settles (C (Z (I :: e)) r)
  dense : ∀ {x}, Tail e x → Settles (C (Z (Z x)) r)
  returned : ∀ {x}, Return e x → Settles (D x r)

variable {e r : Word}

theorem Ready.v (h : Ready e r) : Ready e (V r) :=
  ⟨Rank.reaches_of_reaches (cV _ _) h.second,
   Rank.reaches_of_reaches (cV _ _) (h.dense .one),
   fun _ => Rank.reaches_of_reaches (cV _ _) (h.dense (.zero _)),
   fun t => Rank.reaches_of_reaches (dV _ _) (h.returned (.more t))⟩

theorem Ready.orbit (h : Ready e r) : Orbit r where
  a _ := h.returned (.a (.zero _))
  b _ := h.returned (.b (.zero _))
  s _ _ := h.returned (.more (.a (tail_train _ _ _)))
  c _ := h.dense (.single _)
  d _ := h.returned (.a (.single _))
  a4 _ := h.returned (.more (.a (.zero _)))
  b11 _ := h.returned (.more (.b (.zero _)))
  a7 _ _ := h.returned (.more (.more (.a (tail_train _ _ _))))
  b8 _ _ := h.returned (.b (tail_train _ _ _))

theorem Ready.accept (h : Ready e r) (a : Above r) : Accept e (V r) where
  above := a.v
  orbit := h.v.orbit
  dense := h.v.dense
  left t := h.v.returned (.a t)
  shortC t := Rank.reaches_of_reaches (cV _ _) (h.dense t)
  pair p := by subst e; exact h.v.returned .pair
  small := Rank.reaches_of_reaches (dV _ _) (h.returned .special)
  large t := Rank.reaches_of_reaches (dV _ _) (h.returned (.b t))

theorem Ready.u (h : Ready e r) (a : Above r) (b : Boundary e) : Ready e (U r) :=
  ⟨Rank.reaches_of_reaches (cU _ _) (h.returned .pair),
   Rank.reaches_of_reaches (cU _ _) (h.returned .small),
   fun t => Rank.reaches_of_reaches (cU _ _) (h.returned (.a t)),
   fun t => Rank.reaches_of_reaches (fromD _ _) ((h.accept a).scan b t)⟩

theorem pairL : Settles (D [I,I] (U L)) :=
  Rank.reaches_of_reaches
    (((fromD _ _).trans (all2 _)).trans (dV _ _))
    (Rank.reaches_of_reaches (((fromL _).trans (all5 _)).trans (cU _ _)) (dL _))

theorem acceptL (e) : Accept e (U L) where
  above := .u .blank
  orbit := orbitL.next
  dense _ := Rank.reaches_of_reaches (cU _ _) (dL _)
  left _ := Rank.reaches_of_reaches (turnA _ _) (cL _)
  shortC _ := Rank.reaches_of_reaches (cU _ _) (dL _)
  pair _ := pairL
  small := Rank.reaches_of_reaches (((fromD _ _).trans (stepU _ _)).trans (stepU _ _)) (halt _ _)
  large _ := Rank.reaches_of_reaches
    (((fromD _ _).trans (fiveZ _ _)).trans (cV _ _)) (cL _)

theorem ready (a : Above r) (b : Boundary e) : Ready e r := by
  induction a with
  | solved c d => exact ⟨c _, c _, fun _ => c _, fun _ => d _⟩
  | blank =>
    exact ⟨cL _, cL _, fun _ => cL _,
      fun t => Rank.reaches_of_reaches (fromL _) ((acceptL _).scan b t)⟩
  | u a ih => exact ih.u a b
  | v _ ih => exact ih.v

theorem total (w : Word) : ∀ r, Above r →
    Settles (F w r) ∧ Settles (F (I :: w) r) ∧ Settles (F (I :: O :: w) r) := by
  induction w with
  | nil =>
    have h : ∀ r, Above r → Settles (F [] r) :=
      fun r a => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩
        (ready a (e := []) (.inl rfl)).first
    exact fun r a => ⟨h _ a, Rank.reaches_of_reaches ⟨3, rfl⟩ (h _ a.v),
      Rank.reaches_of_reaches ⟨3, rfl⟩ (h _ a.v)⟩
  | cons i w ih =>
    intro r a
    rcases bit i with rfl | rfl
    · exact ⟨Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (ready a (.inr ih)).first,
        (ih _ a).2.2, Rank.reaches_of_reaches (stepV _ _) (ih _ a.v).1⟩
    exact ⟨(ih _ a).2.1, Rank.reaches_of_reaches (stepU _ _) (ih _ a.u).1, halt _ _⟩

end Decidability.M4N2.Crawlers.T27
