import Decidability.M4N2.Counters.M4.Region

/-!
# Direct exits from a block or a triple
-/

namespace Decidability.M4N2.Counters.M4

open Out Mode

variable {x y z u v w : Word} {i j k n : Nat} {r : Out}

/-- Three A returns on X either leave 0010000 or reach another triple. -/
def Exit (y : Word) : Prop :=
  (∃ t, y = P (U t)) ∨ ∃ j t, y = U (X j t)

theorem Exit.region (h : Exit w) : Region w := by
  rcases h with ⟨_,rfl⟩ | ⟨_,_,rfl⟩
  · exact .plain
  · exact .triple

theorem triple_a (g : G (U (X i w)) (a y)) :
    ∃ j t, F i w (2*(j+1)) t ∧ y = X (j+1) t := by
  obtain ⟨j,t,rfl,h⟩ := (seq_of_scan g).count
  cases j with
  | zero => exact (Nat.not_lt_zero _ (F.positive h)).elim
  | succ => exact ⟨_,_,h,rfl⟩

theorem triple_b (g : G (U (X i w)) (b y)) :
    ∃ j t, F i w (2*j+1) t ∧ y = X j t := by
  obtain ⟨j,t,rfl,h⟩ := (seq_of_scan g).count
  exact ⟨_,_,h,rfl⟩

theorem qx_b (h : G (V (X i w)) (b y)) :
    (i = 0 ∧ y = P (U (pair w))) ∨
    (∃ k j t, i = k+1 ∧ F k w (2*(j+1)) t ∧ y = U (X j t)) := by
  obtain ⟨x,z,p,q,r⟩ := v_b h
  cases i with
  | zero =>
    cases p.unique (plain _)
    cases q.unique (plain _)
    cases r.unique (plain _)
    exact .inl ⟨rfl,rfl⟩
  | succ i =>
    cases p.unique (paired _)
    obtain ⟨j,t,g,rfl⟩ := triple_a q
    cases r.unique (paired _)
    exact .inr ⟨_,_,_,rfl,g,rfl⟩

theorem qx_exit (h : G (V (X i w)) (b y)) : Exit y := by
  rcases qx_b h with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,_,rfl⟩

theorem qx_a (h : G (V (X i w)) (a y)) :
    ∃ k j t, i = k+1 ∧ F k w (2*j+1) t ∧ y = V (X j t) := by
  cases i with
  | zero => cases h.unique (.aa (plain _) (plain _) (plain _))
  | succ i =>
    rcases v_a h with ⟨_,p,_⟩ | ⟨_,_,p,q,rfl⟩ | ⟨_,_,_,p,q,r,_⟩
    · cases p.unique (paired _)
    · cases p.unique (paired _)
      obtain ⟨_,_,g,rfl⟩ := triple_b q
      exact ⟨_,_,_,rfl,g,rfl⟩
    · cases p.unique (paired _)
      obtain ⟨_,_,_,rfl⟩ := triple_a q
      cases r.unique (paired _)

theorem F.two_pair (g : F 1 (pair w) 2 y) : Exit y := by
  obtain ⟨_,_,p,q,f⟩ := g.two
  cases p.unique (paired _)
  obtain ⟨_,_,rfl⟩ := (seq_of_scan q).block
  exact qx_exit f

theorem F.noPlain (g : F 1 (P w) (k+2) y) : False := by
  obtain ⟨_,p,_⟩ := g.oneNext
  cases p.unique (.aa (plain _) (plain _) (plain _))

theorem F.noTripleTwo (g : F 1 (U (X i w)) 2 y) : False := by
  obtain ⟨_,_,p,q,_⟩ := g.two
  obtain ⟨_,_,_,rfl⟩ := triple_a p
  cases q.unique (paired _)

theorem F.two_exit (h : Region w) (g : F 1 w 2 y) : Exit y := by
  cases h with
  | plain => exact g.noPlain.elim
  | @block i w =>
    cases i with
    | zero => exact g.noPlain.elim
    | succ => exact g.two_pair
  | triple => exact g.noTripleTwo.elim

theorem F.noBlockFour (g : F 1 (X i w) 4 y) : False := by
  obtain ⟨_,p,q⟩ := g.oneNext (k:=2)
  obtain ⟨_,_,_,_,_,rfl⟩ := qx_a p
  obtain ⟨_,h,r⟩ := show ∃ z, G (V (X _ _)) (a z) ∧ Probe z 1 y from by
    cases q with | more a b => exact ⟨_,a,b⟩
  obtain ⟨_,_,_,_,_,rfl⟩ := qx_a h
  cases r with
  | more p _ => cases p.unique .zi

end Decidability.M4N2.Counters.M4
