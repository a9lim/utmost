import Decidability.M4N2.Gliders.M7.Outer

/-!
# The restrictions on the three explicit M7 returns

The prefix exclusions are passed from one level to the next by
the rules for two and four leading ones. Six or more leading ones
leave at least four odd runs.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

variable {a b k n i j l : Nat} {x y z : Word}

theorem third_tail (p : Third (I :: x)) (u) : x ≠ I :: P u := by
  obtain ⟨m,v,e⟩ := p
  intro h
  subst x
  cases m <;> cases e

theorem level_two (g : Mark l 0 i j (I :: x)) (p : R turn (runs 0 i j 0 x) y) :
    Level (l+1) y := by
  obtain rfl := dest p (two i j 0 x)
  apply Mark.frame (k := i) (b := 1) (i := j) (j := 0) (x := x)
  refine ⟨fun e => False.elim (by omega),fun _ => .inr ⟨rfl,rfl⟩,
    fun _ _ _ => third_tail (g.third rfl),by omega,?_⟩
  intro h _ _ u e
  exact g.second (by omega) rfl u (congrArg (I :: ·) e)

theorem level_four (g : Mark l 1 i j (I :: x)) (p : R turn (runs 1 i j 0 x) y) :
    Level (l+1) y := by
  obtain rfl := dest p (four i j 0 x)
  apply Mark.frame (k := 0) (b := i) (i := 1) (j := j) (x := oddRun 0 x)
  have t : Third (oddRun 0 x) := ⟨_,_,rfl⟩
  refine ⟨fun _ => t,fun _ => .inl t,by omega,?_,fun _ _ _ _ e => by cases e⟩
  intro h e u eq
  have v := (List.cons.inj (List.cons.inj eq).2).2
  exact g.first (by omega) rfl e u (congrArg (I :: ·) v)

theorem four_odd (i j k n x l) : Level l
    (P (H (oddRun i (oddRun j (oddRun k (oddRun n x)))))) := by
  apply Mark.frame (k := 0) (b := 0) (i := i) (j := j) (x := oddRun k (oddRun n x))
  have t : Third (oddRun k (oddRun n x)) := ⟨_,_,rfl⟩
  exact ⟨fun _ => t,fun _ => .inl t,by omega,
    fun _ _ u => Third.no_gap (x := oddRun n x) ⟨n,x,rfl⟩ k (O :: u),by omega⟩

theorem level_many {m} (p : R turn (runs (k+2) i j m x) y) (l) : Level l y := by
  obtain rfl := dest p (many k i j m x)
  match k with
  | 0 => exact four_odd i 1 j m x l
  | 1 => exact four_odd 0 i 1 j (oddRun m x) l
  | 2 => exact four_odd 0 0 i 1 (oddRun j (oddRun m x)) l
  | 3 => exact four_odd 0 0 0 i (A (oddRun j (oddRun m x))) l
  | _+4 => exact four_odd 0 0 0 0 _ l

theorem level_one (g : Mark l b i j (I :: x)) (p : R turn (runs b i j 0 x) y) :
    Level (l+1) y := by
  match b with
  | 0 => exact level_two g p
  | 1 => exact level_four g p
  | _+2 => exact level_many p _

theorem level_later {m} (g : Mark l b i j (zeros (2*(m+1)) (I :: x)))
    (p : R turn (runs b i j (m+1) x) y) : Level (l+1) y := by
  match b with
  | 0 =>
    obtain ⟨_,_,e⟩ := g.third rfl
    cases e
  | 1 =>
    obtain rfl := dest p (four i j (m+1) x)
    apply Mark.frame (k := 0) (b := i) (i := 1) (j := j) (x := oddRun (m+1) x)
    have t : Third (oddRun (m+1) x) := ⟨_,_,rfl⟩
    exact ⟨fun _ => t,fun _ => .inl t,by omega,(fun _ _ _ e => by cases e),
      fun _ _ _ _ e => by cases e⟩
  | _+2 => exact level_many p _

end Decidability.M4N2.Gliders.M7
