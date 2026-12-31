import Decidability.M4N2.Narrow.N27.Words

/-!
# At most five returns in a row at equal cost

Each clean D exit produces 11 and restarts with a 0 before it.
That forces the pair rule next. The result then starts with 00
and has an even number of leading zeros. Only the reset rule can
apply there. The last two forced prefixes are 01100 and 0011.
-/

namespace Decidability.M4N2.Narrow.N27

open Out

inductive Clean : Word → Out → Prop where
  | one : Clean (I :: w) (d (P (I :: w)))
  | pair : Clean (O :: w) (c x) → Clean (O :: P w) (c (Z x))
  | stretch : Clean w (d x) → Clean (T w) (c (P x))
  | reset : Clean w (c x) → Clean (T w) (d (P (Z x)))

def Parity (w : Word) : Out → Prop
  | stop => False
  | c x => odd w = 1 ∧ odd x = 0
  | d x => odd w = 0 ∧ odd x = 0

variable {w x : Word} {u : Out}

theorem Clean.parity (h : Clean w u) : Parity w u := by
  induction h with
  | one => exact ⟨rfl, rfl⟩
  | pair _ g => exact ⟨rfl, (odd_Z _).trans g.2⟩
  | stretch _ g =>
    exact ⟨by rw [T, odd_O, odd_Z, g.1], rfl⟩
  | reset _ g =>
    exact ⟨by rw [T, odd_O, odd_Z, g.1], rfl⟩

theorem Clean.d_head (h : Clean w (d x)) : ∃ v, x = P v := by
  cases h with
  | one | reset => exact ⟨_, rfl⟩

def restart : Out → Word
  | stop => []
  | c x => x
  | d x => O :: x

def Budget : Nat → Word → Prop
  | 0, w => ∀ ⦃u⦄, Clean w u → False
  | m+1, w => ∀ ⦃u⦄, Clean w u → Budget m (restart u)

theorem last (w) : Budget 0 (Z (P w)) := by
  intro u h
  cases h

theorem afterReset (w) : Budget 1 (O :: P (Z w)) := by
  intro u h
  cases h with
  | pair g =>
    cases g with
    | stretch => exact last _

theorem afterPair (w) (e : odd w = 0) : Budget 2 (Z w) := by
  intro u h
  have g : odd (Z w) = 0 := (odd_Z _).trans e
  cases u with
  | stop => exact h.parity.elim
  | c x => exact (Nat.zero_ne_one (g.symm.trans h.parity.1)).elim
  | d x =>
    cases h with
    | reset => exact afterReset _

theorem afterD (w) : Budget 3 (O :: P w) := by
  intro u h
  cases h with
  | pair g => exact afterPair _ g.parity.2

theorem afterC (w) (e : odd w = 0) : Budget 4 w := by
  intro u h
  cases u with
  | stop => exact h.parity.elim
  | c x => exact (Nat.zero_ne_one (e.symm.trans h.parity.1)).elim
  | d x =>
    obtain ⟨v, rfl⟩ := h.d_head
    exact afterD v

theorem Budget.succ {m} (h : Budget m w) : Budget (m+1) w := by
  induction m generalizing w with
  | zero => exact fun ⦃_⦄ g => (h g).elim
  | succ m ih => exact fun ⦃_⦄ g => ih (h g)

theorem budget (w) : Budget 5 w := by
  intro u h
  cases u with
  | stop => exact h.parity.elim
  | c x => exact afterC _ h.parity.2
  | d x =>
    obtain ⟨v, rfl⟩ := h.d_head
    exact (afterD v).succ

/-- The five-return allowance is sharp, already on nine zeros and a 1. -/
theorem sharp : ¬ Budget 4 (T (T (T [I]))) := by
  intro h
  have b := h (.stretch (.reset (.stretch .one)))
  have b := b .one
  have b := b (.pair (.pair (.pair (.stretch .one))))
  have b := b (.reset (.stretch .one))
  exact b (.pair (.stretch .one))

end Decidability.M4N2.Narrow.N27
