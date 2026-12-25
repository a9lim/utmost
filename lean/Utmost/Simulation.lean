import Utmost.Halting

/-!
# Many-steps-to-one simulation

`Utmost/Symmetry.lean` has the one-to-one case: a map of configurations that
commutes with a single step (`run_semiconj`, `halts_semiconj`). A universality
proof needs the looser case, where one step of the simulated system is matched
by a positive number of steps of the simulator and the two halt in different
ways.

The lemma here is stated for two bare step functions `f` and `g`, each with a
boolean "halted" predicate, and a relation `R` between their states. It asks
for four things:

- `hstable`: a halted target state stays halted;
- `hsim`: from related states, with the source not yet halted, the target
  reaches a state related to the source's successor in at least one step;
- `hfwd`: related to a halted source state, the target eventually halts;
- `hback`: a halted target state is related only to source states that
  eventually halt.

and gives halting equivalence for related states. `hfwd` and `hback` say
"eventually" so that a simulator may clean up before it halts, and so that a
source that is one step from halting may already be encoded as a halted target.

`run_eq_iter` and `halts_iff_iter` connect the lemma to `run` and `Halts`.
-/

namespace Utmost

universe u v

/-- Iterate `f` exactly `k` times, applying `f` to the argument first. -/
def iter {α : Type u} (f : α → α) : Nat → α → α
  | 0, a => a
  | k + 1, a => iter f k (f a)

theorem iter_add {α : Type u} (f : α → α) (a b : Nat) (x : α) :
    iter f (a + b) x = iter f b (iter f a x) := by
  induction a generalizing x with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (f x)

/-- A predicate that one step preserves is preserved by every later step. -/
theorem iter_stable {α : Type u} (f : α → α) (h : α → Bool)
    (hstable : ∀ a, h a = true → h (f a) = true) {j k : Nat} (hjk : j ≤ k) (a : α)
    (hj : h (iter f j a) = true) : h (iter f k a) = true := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  rw [iter_add]
  generalize iter f j a = b at hj
  induction d generalizing b with
  | zero => exact hj
  | succ d ih => exact ih (f b) (hstable b hj)

/-- Halting equivalence from a many-steps-to-one simulation. -/
theorem halts_iff_of_simulation {α : Type u} {β : Type v}
    (f : α → α) (g : β → β) (hα : α → Bool) (hβ : β → Bool) (R : α → β → Prop)
    (hstable : ∀ b, hβ b = true → hβ (g b) = true)
    (hfwd : ∀ a b, R a b → hα a = true → ∃ k, hβ (iter g k b) = true)
    (hback : ∀ a b, R a b → hβ b = true → ∃ k, hα (iter f k a) = true)
    (hsim : ∀ a b, R a b → hα a = false → ∃ k, 0 < k ∧ R (f a) (iter g k b))
    {a : α} {b : β} (h : R a b) :
    (∃ k, hβ (iter g k b) = true) ↔ (∃ k, hα (iter f k a) = true) := by
  constructor
  · rintro ⟨n, hn⟩
    induction n using Nat.strongRecOn generalizing a b with
    | _ n ih =>
      cases ha : hα a with
      | true => exact ⟨0, ha⟩
      | false =>
        obtain ⟨k, hk, hR⟩ := hsim a b h ha
        by_cases hkn : k ≤ n
        · have hn' : hβ (iter g (n - k) (iter g k b)) = true := by
            rw [← iter_add, Nat.add_sub_cancel' hkn]
            exact hn
          obtain ⟨j, hj⟩ := ih (n - k) (by omega) hR hn'
          exact ⟨j + 1, hj⟩
        · have hk' : hβ (iter g k b) = true :=
            iter_stable g hβ hstable (by omega) b hn
          obtain ⟨j, hj⟩ := hback _ _ hR hk'
          exact ⟨j + 1, hj⟩
  · rintro ⟨n, hn⟩
    induction n generalizing a b with
    | zero => exact hfwd a b h hn
    | succ n ih =>
      cases ha : hα a with
      | true => exact hfwd a b h ha
      | false =>
        obtain ⟨k, _, hR⟩ := hsim a b h ha
        obtain ⟨j, hj⟩ := ih hR hn
        exact ⟨k + j, by rw [iter_add]; exact hj⟩

/-- The special case of a function between the two state spaces that keeps
    halted and running states apart. -/
theorem halts_iff_of_simulation_fun {α : Type u} {β : Type v}
    (f : α → α) (g : β → β) (hα : α → Bool) (hβ : β → Bool) (enc : α → β)
    (hstable : ∀ b, hβ b = true → hβ (g b) = true)
    (hhalt : ∀ a, hβ (enc a) = hα a)
    (hsim : ∀ a, hα a = false → ∃ k, 0 < k ∧ iter g k (enc a) = enc (f a)) (a : α) :
    (∃ k, hβ (iter g k (enc a)) = true) ↔ (∃ k, hα (iter f k a) = true) := by
  refine halts_iff_of_simulation f g hα hβ (fun a b => b = enc a) hstable ?_ ?_ ?_ rfl
  · rintro a b rfl ha
    exact ⟨0, (hhalt a).trans ha⟩
  · rintro a b rfl hb
    exact ⟨0, (hhalt a).symm.trans hb⟩
  · rintro a b rfl ha
    exact hsim a ha

/-! ## Turing machines as step functions -/

theorem run_eq_iter {m n : Nat} [NeZero n] (M : TM m n) (k : Nat) (c : Config m n) :
    run M k c = iter (step M) k c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih (step M c)

theorem halts_iff_iter {m n : Nat} [NeZero n] (M : TM m n) (c : Config m n) :
    Halts M c ↔ ∃ k, (iter (step M) k c).isHalted = true := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← run_eq_iter]; exact hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [run_eq_iter]; exact hk⟩

/-- A halted configuration of a Turing machine stays halted. -/
theorem isHalted_step {m n : Nat} [NeZero n] (M : TM m n) (c : Config m n)
    (h : c.isHalted = true) : (step M c).isHalted = true := by
  cases c with
  | halted t => rfl
  | running q t => exact absurd h Bool.false_ne_true

end Utmost
