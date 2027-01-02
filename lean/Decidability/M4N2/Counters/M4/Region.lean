import Decidability.M4N2.Counters.M4.Low

/-!
# Regions reached by three A returns
-/

namespace Decidability.M4N2.Counters.M4

open Out Mode

variable {x y z u v w : Word} {i j k n : Nat} {r : Out}

/-- Tighten Zone by requiring an actual 0010 prefix in the first case. -/
inductive Region : Word → Prop where
  | plain : Region (P t)
  | block : Region (X m t)
  | triple : Region (U (X m t))

theorem Region.zone (h : Region w) : Zone w := by
  cases h with
  | plain => exact .plain
  | block => exact .block
  | triple => exact .triple

theorem Zone.advance (h : Zone w) (g : G w (a y)) : Region y := by
  cases h with
  | plain => cases g.unique (M4.plain _); exact .plain
  | @block n t =>
    cases n with
    | zero => cases g.unique (M4.plain _); exact .plain
    | succ => cases g.unique (paired _); exact .triple
  | triple =>
    obtain ⟨_,_,rfl⟩ := (seq_of_scan g).block
    exact .block

theorem Zone.three (h : Zone w) (g : G (V w) (b y)) : Region y := by
  obtain ⟨x, z, p, q, t⟩ := v_b g
  exact ((h.next p).next q).advance t

theorem after_region (g : G w (a x)) (h : G x (b y)) : Region y := by
  generalize e : a x = r at g
  cases g with
  | empty | cut | mid => cases e
  | @i t =>
    cases e
    match t with
    | [] => cases h.unique (.cut .zero)
    | i :: t =>
      rcases bit i with rfl | rfl
      · obtain ⟨_,_,rfl⟩ := (seq_of_scan h).block
        exact .block
      · cases h.unique (M4.plain _)
  | rb => cases e; cases h.unique (M4.plain _)
  | ab p q => cases e; exact (after p q).three h
  | @aa _ _ _ r _ _ _ =>
    cases r <;> cases e
    cases h.unique (paired _)

/-- Classify an A return on the 010 branch. -/
theorem v_a (g : G (V w) (a x)) :
    (∃ t, G w (b t) ∧ x = P t) ∨
    (∃ u t, G w (a u) ∧ G u (b t) ∧ x = V t) ∨
    (∃ u v t, G w (a u) ∧ G u (a v) ∧ G v (b t) ∧ x = pair t) := by
  obtain ⟨r,p⟩ := scans (pair w)
  cases r with
  | stop => cases g.unique (.cut p)
  | b => cases g.unique (.rb p); exact .inl ⟨_,p,rfl⟩
  | a u =>
    obtain ⟨s,q⟩ := scans (pair u)
    cases s with
    | stop => cases g.unique (.mid p q)
    | b => cases g.unique (.ab p q); exact .inr (.inl ⟨_,_,p,q,rfl⟩)
    | a v =>
      obtain ⟨r,t⟩ := scans (pair v)
      have e := g.unique (.aa p q t)
      cases r <;> cases e
      exact .inr (.inr ⟨_,_,_,p,q,t,rfl⟩)

theorem F.two (g : F 1 w 2 y) :
    ∃ u t, G w (a u) ∧ G u (b t) ∧ G (V t) (b y) := by
  obtain ⟨x,p,h⟩ := g.oneNext (k:=0)
  have f := h.ends
  rcases v_a p with ⟨_,_,rfl⟩ | ⟨u,t,q,s,rfl⟩ | ⟨_,_,_,_,_,_,rfl⟩
  · cases f.unique (M4.plain _)
  · exact ⟨_,_,q,s,f⟩
  · cases f.unique (paired _)

theorem F.two_region (g : F 1 w 2 y) : Region y := by
  obtain ⟨_,_,p,q,f⟩ := g.two
  exact (after p q).three f

end Decidability.M4N2.Counters.M4
