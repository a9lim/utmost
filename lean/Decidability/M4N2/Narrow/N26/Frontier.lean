import Decidability.M4N2.Narrow.N26.Restart

/-!
# The right frontier of #26

First handle a stack of pairs followed by 0 and a word with a
suitable head. The induction measures only that final word. This
settles every B restart. General stacks then follow by another
induction on the word after the stack.
-/

namespace Decidability.M4N2.Narrow.N26

open Out

variable {w x : Word}

theorem even_c (h : Scan w (c x)) (k : Nat) : Front (even k w) := by
  cases k with
  | zero => exact Front.of_c h
  | succ k => exact Front.of_stop (.p (h.odd_c k))

theorem after_zero (w) :
    (Head w → ∀ k, Front (even k (O :: w))) ∧ (Paired w → ∀ k, Q k w) := by
  generalize he : val w = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    have ih := fun z (h : val z < val w) => prev _ (he ▸ h) z rfl
    constructor
    · intro hw k
      rcases hw.zero with a | ⟨_, a⟩ | ⟨y, a⟩ | ⟨y, a⟩
      · exact Front.of_stop (a.even_stop k)
      · exact even_c a k
      · exact Front.of_d (a.zero.even_d k) ((ih y a.falls).2 a.paired k)
      · obtain ⟨u, rfl⟩ := hw.d a
        exact Front.bd ((Scan.d0 a).even_b k) (Scan.zz.even_d k)
    · intro hw k
      rcases hw.head.cases with a | ⟨x, a⟩ | ⟨x, a⟩
      · exact Front.of_stop ((Scan.end0 a).odd_stop k)
      · apply q_b a
        intro _ _ u _ _ _ hu
        exact special k u hu
      · obtain ⟨u, eq, hu⟩ := hw.d a
        cases eq
        have l : val x < val w := by
          have lt : 1 + 2 * (0 + 2 * val x) < val w := a.falls
          omega
        apply Front.of_d ((Scan.d0 a).odd_b k)
        apply Front.of_d (Scan.zz.even_d (k+1))
        rw [even_p]
        exact (ih x l).1 hu (k+2)

theorem b_done (p : Scan w (b x)) : Front w := by
  apply Front.of_b p
  intro _ z _ _ hz
  exact (after_zero z).2 hz 1

theorem stacks (w) : (∀ k, Front (even k w)) ∧ ∀ k, Front (odd k w) := by
  generalize he : val w = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    have ih := fun z (h : val z < val w) => prev _ (he ▸ h) z rfl
    obtain ⟨r, p⟩ := scans w
    cases r with
    | stop =>
      exact ⟨fun k => Front.of_stop (p.even_stop k), fun k => Front.of_stop (p.odd_stop k)⟩
    | c => exact ⟨even_c p, fun k => Front.of_stop (p.odd_c k)⟩
    | b x => exact ⟨fun k => b_done (p.even_b k),
        fun k => Front.of_d (p.odd_b k) ((ih x p.falls).1 (k+1))⟩
    | d x => exact ⟨fun k => Front.of_d (p.even_d k) ((ih x p.falls).2 k),
        fun k => b_done (p.odd_d k)⟩

theorem frontier (w) : Front w := (stacks w).1 0

end Decidability.M4N2.Narrow.N26
