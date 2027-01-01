import Decidability.M4N2.Counters.M4.Exit

/-!
# Three probes govern a direct return on a triple
-/

namespace Decidability.M4N2.Counters.M4

open Out Mode

variable {x y z u v w : Word} {i j k n : Nat} {r : Out}

theorem scanUX (i w) : ∃ t, Scan (U (X i w)) (b (pair t)) := by
  cases i with
  | zero => exact ⟨_, .zz (.zz .zi)⟩
  | succ => exact ⟨_, .zz .zi⟩

theorem Probe.split (g : Probe w (k+1) y) : ∃ x, Scan w (a x) ∧ Probe x k y := by
  cases g with | more p q => exact ⟨_,p,q⟩

theorem Probe.oneP (g : Probe (P w) 1 y) :
    ∃ t, G w (a t) ∧ G t (b y) := by
  obtain ⟨r,h⟩ := scans (pair w)
  obtain ⟨x,p,q⟩ := g.split
  have e := p.unique (.zz h)
  cases r <;> cases e
  exact ⟨_,h,q.ends⟩

theorem F.fourP (p : F 0 (P (U w)) 4 y) : Exit y := by
  obtain ⟨v,h,r⟩ := p.zeroFour
  obtain ⟨x,q,t⟩ := h.split
  obtain ⟨a,g⟩ := scans (pair (U w))
  have e := q.unique (.zz g)
  cases a <;> cases e
  obtain ⟨i,z,rfl⟩ := (seq_of_scan g).block
  obtain ⟨_,f,u⟩ := t.split
  have h := u.ends
  cases i with
  | zero =>
    cases f.unique (plain _)
    obtain ⟨o,j⟩ := scans (pair (O :: pair z))
    have e := h.unique (.zz j)
    cases o <;> cases e
    exact r.two_pair
  | succ =>
    cases f.unique (paired _)
    obtain ⟨_,l⟩ := scanUX _ _
    cases h.unique l
    exact r.two_pair

theorem F.noZeroTripleFour (g : F 0 (U (X i w)) 4 y) : False := by
  obtain ⟨_,h,_⟩ := g.zeroFour
  obtain ⟨_,p,_⟩ := h.split
  obtain ⟨_,f⟩ := scanUX _ _
  cases p.unique f

def Three (i : Nat) (w : Word) (j : Nat) (y : Word) : Prop :=
  ∃ k x l z, F i w (2*k+5) x ∧ F k x (2*l+3) z ∧ F l z (2*j+2) y

theorem F.tripleFour (g : F 1 (U (X i w)) 4 y) :
    (∃ t, y = P (U (pair t))) ∨ ∃ j t, Three i w j t ∧ y = U (X j t) := by
  obtain ⟨x,p,q⟩ := g.oneNext (k:=2)
  obtain ⟨_,h,u⟩ := q.split
  rcases v_a p with ⟨_,r,rfl⟩ | ⟨_,_,r,s,_⟩ | ⟨_,_,_,r,s,t,rfl⟩
  · obtain ⟨k,v,f,rfl⟩ := triple_b r
    cases h.unique (plain _)
    obtain ⟨_,e,t⟩ := u.oneP
    cases k with
    | zero =>
      obtain ⟨j,w,rfl⟩ := (seq_of_scan e).block
      obtain ⟨_,a⟩ := x_step j w
      cases t.unique a
    | succ k =>
      obtain ⟨m,l,z,rfl,d,rfl⟩ := qx_a e
      rcases qx_b t with ⟨_,rfl⟩ | ⟨n,j,x,rfl,a,rfl⟩
      · exact .inl ⟨_,rfl⟩
      · exact .inr ⟨j,x,⟨m,v,n,z,by simpa only [Nat.mul_succ] using f,
          by simpa only [Nat.mul_succ] using d,by simpa only [Nat.mul_succ] using a⟩,rfl⟩
  · obtain ⟨_,_,_,rfl⟩ := triple_a r
    cases s.unique (paired _)
  · obtain ⟨_,_,_,rfl⟩ := triple_a r
    cases s.unique (paired _)
    obtain ⟨j,d,_,rfl⟩ := triple_b t
    cases h.unique (paired _)
    obtain ⟨_,v⟩ := scanUX j d
    obtain ⟨_,a,_⟩ := u.split
    cases a.unique v

end Decidability.M4N2.Counters.M4
