import Decidability.M4N2.Crawlers.T17.Bounds

/-!
# Termination of the seven T17 scans
-/

namespace Decidability.M4N2.Crawlers.T17

open Utmost Mode Tag Frame

variable {x y z u v w : Stack} {a b k : Mode} {q t : Tag} {l r : Word}

/-- The suffix beyond the stack. The last assumption handles a lone
m with no further frame to tell us what follows its 0. -/
structure Seed (l : Word) : Prop where
  a : ∀ r, Settles (A l r)
  b : ∀ r, Settles (B l r)
  extra : ∀ r, Settles (B (O :: l) r)

def Ends (l a w) := ∀ r, Settles (start l a w r)
def Pass (l a w q x) := ∀ r, Reaches machine (start l a w r) (finish l q x r)
def Ready (l a w) := Ends l a w ∨ ∃ q x, Pass l a w q x ∧ Bound a q w x
def Smaller (l a w) := ∀ k v, rank k v < rank a w → Ready l k v

theorem again (prev : Smaller l a (v ++ w)) (e : Bound k t w x)
    (h : Nested v a k t b (color w))
    (go : ∀ r, Reaches machine (start l a (v ++ w) r) (start l b x r)) :
    Ready l a (v ++ w) := by
  rcases prev b x (e.inner h) with f | ⟨q,y,g,d⟩
  · exact .inl fun r => Rank.reaches_of_reaches (go r) (f r)
  exact .inr ⟨q,y,fun r => (go r).trans (g r),e.nest h d⟩

/-- Supply a 1 to an earlier scan. With 10 retained, 101
changes to a pending 0 and starts R0. -/
theorem feedI (prev : Smaller l a (v ++ w)) (check : FeedI v a k (color w))
    (go : ∀ r, Reaches machine (start l a (v ++ w) r) (start l k w (I :: r))) :
    Ready l a (v ++ w) := by
  obtain ⟨first,z,o,t⟩ := check
  rcases prev k w (rank_first first) with f | ⟨q,x,g,e⟩
  · exact .inl fun r => Rank.reaches_of_reaches (go r) (f _)
  have s (r) := (go r).trans (g _)
  cases q with
  | bare => exact .inr ⟨one,x,s,e.direct z⟩
  | one => exact .inr ⟨bare,n :: x,fun r => (s r).trans (readII _ r),e.direct o⟩
  | two => exact again prev e t (fun r => (s r).trans (readIOI _ r))

theorem feedO (prev : Smaller l R0 w) : Ready l R0 w := by
  obtain ⟨first,z,o,t⟩ := feedO_check (color w)
  rcases prev R w (rank_first first) with f | ⟨q,x,g,e⟩
  · exact .inl fun r => f (O :: r)
  cases q with
  | bare => exact .inr ⟨bare,m :: x,fun r => (g (O :: r)).trans (readO _ _),e.direct z⟩
  | one => exact .inr ⟨two,x,fun r => g (O :: r),e.direct o⟩
  | two => exact again prev e t (fun r => (g (O :: r)).trans (readIOO _ r))

theorem scanP (seed : Seed l) (prev : Smaller l P w) : Ready l P w := by
  match w with
  | [] => exact .inl fun r => seed.a _
  | n :: w =>
    obtain ⟨first,s⟩ := nP_check (color w)
    rcases prev R w (rank_first first) with f | ⟨q,x,g,e⟩
    · exact .inl fun r => Rank.reaches_of_reaches (nP _ r) (f r)
    exact .inr ⟨q,x,fun r => (nP _ r).trans (g r),e.direct (s q)⟩
  | m :: w => exact feedI prev (mP_check (color w)) (fun r => mP _ r)

theorem scanR (seed : Seed l) (prev : Smaller l R w) : Ready l R w := by
  match w with
  | [] => exact .inl fun r => seed.b _
  | n :: w => exact .inr ⟨bare,n :: m :: m :: w,fun r => nR _ r,nR_bound w⟩
  | [m] => exact .inl fun r => seed.extra _
  | m :: j :: w =>
    obtain ⟨first,z,o,t⟩ := mR_check (color (j :: w))
    have go (r) : Reaches machine (start l R (m :: j :: w) r)
        (start l P (j :: w) (block r)) := by
      cases j <;> exact mR _ r
    rcases prev P (j :: w) (rank_first first) with f | ⟨q,x,g,e⟩
    · exact .inl fun r => Rank.reaches_of_reaches (go r) (f _)
    have s (r) := (go r).trans (g _)
    cases q with
    | bare =>
      exact .inr ⟨bare,n :: m :: x,fun r => (s r).trans
        ((readO _ _).trans (readII _ r)),e.direct z⟩
    | one => exact again prev e o (fun r => (s r).trans (readIOI _ (I :: r)))
    | two => exact again prev e t (fun r => (s r).trans (readIOO _ (I :: I :: r)))

theorem ready (seed : Seed l) (a w) : Ready l a w := by
  generalize he : rank a w = d
  induction d using Nat.strongRecOn generalizing a w with
  | _ d prev =>
    have h : Smaller l a w :=
      fun k v lt => prev (rank k v) (he ▸ lt) k v rfl
    cases a with
    | P => exact scanP seed h
    | R => exact scanR seed h
    | R0 => exact feedO h
    | R1 => exact feedI h (r1_check (color w)) (fun _ => ⟨0,rfl⟩)
    | R01 => exact feedI h (r01_check (color w)) (fun _ => ⟨0,rfl⟩)
    | R11 => exact feedI h (r11_check (color w)) (fun _ => ⟨0,rfl⟩)
    | R111 => exact feedI h (r111_check (color w)) (fun _ => ⟨0,rfl⟩)

end Decidability.M4N2.Crawlers.T17
