import Decidability.M4N2.Counters.M4.Direct

/-!
# Entry into the direct iteration on triples
-/

namespace Decidability.M4N2.Counters.M4

open Out Mode

variable {x y z u v w : Word} {i j k n : Nat} {r : Out}

theorem Zone.no_one (h : Zone w) (s : Probe (U w) 1 y) : False := by
  obtain ⟨_,p,q⟩ := s.split
  have t := q.ends
  cases h with
  | plain => cases p.unique (.zz (.zz .zi))
  | @block j v =>
    obtain ⟨_,g⟩ := scanUX j v
    cases p.unique g
  | @triple j v =>
    obtain ⟨r,g⟩ := scans (X j v)
    have e := p.unique (.zz (.zz (.zz g)))
    cases r <;> cases e
    cases t.unique (paired _)

theorem Zone.va (h : Zone w) (p : G (V w) (a x)) :
    ∃ j t, x = P (X j t) ∨ x = V (X j t) ∨ x = pair (X j t) := by
  rcases v_a p with ⟨_,g,rfl⟩ | ⟨_,_,g,q,rfl⟩ | ⟨_,_,_,g,q,r,rfl⟩
  · obtain ⟨_,_,rfl⟩ := h.scan g
    exact ⟨_,_,.inl rfl⟩
  · obtain ⟨_,_,rfl⟩ := (h.next g).scan q
    exact ⟨_,_,.inr (.inl rfl)⟩
  · obtain ⟨_,_,rfl⟩ := ((h.next g).next q).scan r
    exact ⟨_,_,.inr (.inr rfl)⟩

theorem Probe.one_pair_block (g : Probe (pair (X i w)) 1 y) : ∃ t, y = pair t := by
  obtain ⟨_,p,q⟩ := g.split
  cases i with
  | zero =>
    cases p.unique (plain _)
    obtain ⟨r,h⟩ := scans (pair (V w))
    have e := q.ends.unique (.zz h)
    cases r <;> cases e
    exact ⟨_,rfl⟩
  | succ i =>
    cases p.unique (paired _)
    obtain ⟨_,v⟩ := scanUX i w
    cases q.ends.unique v
    exact ⟨_,rfl⟩

theorem Probe.oneP_region (g : Probe (P w) 1 y) : Region y := by
  obtain ⟨_,p,q⟩ := g.oneP
  exact after_region p q

theorem F.four_entry (g : F 1 w 4 y) : Region y ∨ ∃ t, y = pair t := by
  obtain ⟨_,p,q⟩ := g.oneNext (k:=2)
  obtain ⟨_,h,s⟩ := q.split
  rcases v_a p with ⟨_,_,rfl⟩ | ⟨_,_,u,v,rfl⟩ | ⟨_,_,_,_,u,v,rfl⟩
  · cases h.unique (plain _)
    exact .inl s.oneP_region
  · obtain ⟨_,_,e⟩ := (after u v).va h
    rcases e with rfl | rfl | rfl
    · exact .inl s.oneP_region
    · obtain ⟨_,t,_⟩ := s.split
      cases t.unique .zi
    · exact .inr s.one_pair_block
  · cases h.unique (paired _)
    exact ((after u v).no_one s).elim

theorem F.noPairFour (g : F 1 (pair w) 4 y) : False := by
  obtain ⟨_,p,q⟩ := g.oneNext (k:=2)
  obtain ⟨_,h,s⟩ := q.split
  rcases v_a p with ⟨_,r,_⟩ | ⟨_,_,r,t,rfl⟩ | ⟨_,_,_,_,u,v,rfl⟩
  · cases r.unique (paired _)
  · cases r.unique (paired _)
    obtain ⟨_,_,rfl⟩ := (seq_of_scan t).block
    obtain ⟨_,_,_,_,_,rfl⟩ := qx_a h
    obtain ⟨_,a,_⟩ := s.split
    cases a.unique .zi
  · cases h.unique (paired _)
    exact (after u v).no_one s

end Decidability.M4N2.Counters.M4
