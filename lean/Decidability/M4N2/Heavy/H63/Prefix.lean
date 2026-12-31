import Decidability.M4N2.Heavy.H63.Pass

/-!
# Only emitted prefixes matter for #63

Flat changes a prefix and leaves the rest alone. The emitted
prefix with one trailing blank is in ((J|KH)K*)*H. It suffices to
settle those words. As long as rewrites stay inside a settled
prefix, use accessibility there. Any longer rewrite shortens
the remaining suffix and gives a new settled prefix.
-/

namespace Decidability.M4N2.Heavy.H63

inductive Emitted : Word → Prop where
  | last : Emitted (H [])
  | even (n) : Emitted w → Emitted (J (ks n w))
  | odd (n) : Emitted w → Emitted (K (H (ks n w)))

abbrev Before (y x : Word) : Prop := Flat x y

def OnPrefixes : Prop := ∀ w, Emitted w → Acc Before w

variable {w x : Word}

theorem zeros_append (n w v) : zeros n w ++ v = zeros n (w ++ v) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg L ih

theorem ks_append (n w v) : ks n w ++ v = ks n (w ++ v) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg K ih

theorem Flat.prefix (g : Flat w x) :
    ∃ p q r, w = p ++ r ∧ x = q ++ r ∧ Emitted (q ++ [O]) ∧
      ∀ v, Flat (p ++ v) (q ++ v) := by
  induction g with
  | @first r => exact ⟨[I], [O,O], r, rfl, rfl, .last, fun _ => .first⟩
  | even n h _ ih =>
    obtain ⟨p, q, r, rfl, rfl, e, f⟩ := ih
    refine ⟨zeros (2*n+2) (K p), J (ks n q), r, ?_, ?_, ?_, ?_⟩
    · rw [zeros_append]; rfl
    · exact congrArg J (ks_append n q r).symm
    · change Emitted (J (ks n q ++ [O]))
      rw [ks_append]
      exact .even n e
    · intro v
      rw [zeros_append]
      change Flat _ (J (ks n q ++ v))
      rw [ks_append]
      exact .even n h (f v)
  | odd n h _ ih =>
    obtain ⟨p, q, r, rfl, rfl, e, f⟩ := ih
    refine ⟨zeros (2*n+3) (K p), K (H (ks n q)), r, ?_, ?_, ?_, ?_⟩
    · rw [zeros_append]; rfl
    · exact congrArg (fun w => K (H w)) (ks_append n q r).symm
    · change Emitted (K (H (ks n q ++ [O])))
      rw [ks_append]
      exact .odd n e
    · intro v
      rw [zeros_append]
      change Flat _ (K (H (ks n q ++ v)))
      rw [ks_append]
      exact .odd n h (f v)

theorem Flat.append (g : Flat w x) (v) : Flat (w ++ v) (x ++ v) := by
  obtain ⟨p, q, r, rfl, rfl, _, h⟩ := g.prefix
  rw [List.append_assoc, List.append_assoc]
  exact h _

theorem accPrefix (v) (g : Acc Before (w ++ v)) : Acc Before w := by
  generalize he : w ++ v = z at g
  induction g generalizing w with
  | intro z _ ih =>
    constructor
    intro x h
    exact ih _ (he ▸ Flat.append h v) rfl

theorem extendAcc (h : OnPrefixes) (u v) (g : Acc Before u) :
    Acc Before (u ++ v) := by
  generalize he : v.length = n
  induction n using Nat.strongRecOn generalizing u v with
  | _ n prev =>
    induction g with
    | intro u next ih =>
      constructor
      intro x f
      obtain ⟨p, q, r, e, rfl, em, a⟩ := Flat.prefix f
      rcases List.append_eq_append_iff.mp e with ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩
      · cases s with
        | nil =>
          rw [List.append_nil] at a
          exact ih _ (by simpa only [List.append_nil] using a [])
        | cons i s =>
          have l : r.length < n := by simp only [List.length_append, List.length_cons] at he; omega
          exact prev _ l q r (accPrefix [O] (h _ em)) rfl
      · rw [← List.append_assoc]
        exact ih _ (a s)

theorem termination_iff : Termination ↔ OnPrefixes := by
  constructor
  · exact fun h w _ => h w
  · intro h w
    have a : Acc Before [] := by
      constructor
      intro y p
      cases p
    exact extendAcc h [] w a

end Decidability.M4N2.Heavy.H63
