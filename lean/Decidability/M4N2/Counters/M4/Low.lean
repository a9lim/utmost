import Decidability.M4N2.Counters.M4.Probe

/-!
# The two low indices of M4
-/

namespace Decidability.M4N2.Counters.M4

open Out Mode

variable {x y z u v w : Word} {i j k n : Nat} {r : Out}

theorem F.high (p : F (i+2) w k y) : k = 1 := by
  obtain ⟨v,g⟩ := large i w
  exact (p.unique (Seq.odd (j:=0) g)).1

theorem F.zeroStart (w) : Scan (X 0 w) (a (pair (U w))) :=
  .zz (paired _)

theorem F.oneStart (w) : Scan (X 1 w) (a (P (O :: pair w))) :=
  plain _

theorem F.zeroParts (p : F 0 w k y) :
    (∃ i v, Probe w (2*i+1) v ∧ k = 1 ∧ y = X i v) ∨
    (∃ i v j, Probe w (2*i) v ∧ k = j+2 ∧ F i v j y) := by
  obtain ⟨n,rfl,q⟩ := p.unmore (F.zeroStart w)
  rcases probe_or_stop w with g | ⟨m,t,g⟩
  · cases q with
    | done h | more h _ => cases g.unique h
  rcases Nat.mod_two_eq_zero_or_one m with e | e
  · have u : m = 2 * (m / 2) := by omega
    rw [u] at g
    obtain ⟨j,rfl,r⟩ := q.unmore g.even.scan
    exact .inr ⟨_,_,_,g,rfl,r⟩
  · have u : m = 2 * (m / 2) + 1 := by omega
    rw [u] at g
    obtain ⟨rfl,rfl⟩ := q.unique (.done g.odd.scan)
    exact .inl ⟨_,_,g,rfl,rfl⟩

theorem F.oneParts (p : F 1 w k y) :
    (∃ x, G (V w) (b x) ∧ k = 1 ∧ y = pair x) ∨
    (∃ x j, G (V w) (a x) ∧ k = j+2 ∧ Probe (pair x) j y) := by
  obtain ⟨n,rfl,q⟩ := p.unmore (F.oneStart w)
  obtain ⟨r,g⟩ := scans (pair (V w))
  cases r with
  | stop =>
    cases q with
    | done h | more h _ => cases (Scan.zz g).unique h
  | a x =>
    obtain ⟨j,rfl,r⟩ := q.unmore (.zz g)
    exact .inr ⟨_,_,g,rfl,r⟩
  | b x =>
    obtain ⟨rfl,rfl⟩ := q.unique (.done (.zz g))
    exact .inl ⟨_,g,rfl,rfl⟩

theorem F.positive (p : F i w k y) : 0 < k := by
  match i with
  | 0 => obtain ⟨_,rfl,_⟩ := p.unmore (F.zeroStart w); exact Nat.succ_pos _
  | 1 => obtain ⟨_,rfl,_⟩ := p.unmore (F.oneStart w); exact Nat.succ_pos _
  | _+2 => rw [p.high]; decide

theorem F.zero_ne_two (p : F 0 w 2 y) : False := by
  rcases p.zeroParts with ⟨_,_,_,e,_⟩ | ⟨_,_,_,_,e,q⟩
  · cases e
  · have := q.positive
    exfalso; omega

theorem F.zeroFour (p : F 0 w 4 y) : ∃ v, Probe w 2 v ∧ F 1 v 2 y := by
  rcases p.zeroParts with ⟨_,_,_,e,_⟩ | ⟨i,v,j,g,e,q⟩
  · cases e
  have h : j = 2 := by omega
  subst j
  match i with
  | 0 => exact q.zero_ne_two.elim
  | 1 => exact ⟨_,g,q⟩
  | _+2 => cases q.high

theorem F.oneNext (p : F 1 w (k+2) y) :
    ∃ x, G (V w) (a x) ∧ Probe (pair x) k y := by
  rcases p.oneParts with ⟨_,_,e,_⟩ | ⟨x,j,g,e,q⟩
  · cases e
  · cases e
    exact ⟨_,g,q⟩

theorem Step.direct_zero (p : Step direct (j,y) (0,w)) :
    j = 1 ∧ ∃ v, Probe w 2 v ∧ F 1 v 2 y := by
  obtain ⟨_,l,g⟩ := p
  change j < 2 at l
  match j with
  | 0 => exact (F.zero_ne_two (Seq.even (j:=1) g)).elim
  | 1 => exact ⟨rfl,F.zeroFour (Seq.even (j:=2) g)⟩
  | _+2 => exfalso; omega

end Decidability.M4N2.Counters.M4
