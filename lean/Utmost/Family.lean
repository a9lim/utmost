import Utmost.Decidability

/-!
# Families of machines settled by one argument

A `Family` is a test on the transition table together with a decider that is
right for every machine passing the test. It is the form in which a structural
theorem ("every machine that never moves left twice in a row is decidable")
can stand in a class proof next to per-machine certificates: the test is a
boolean on a machine, so a row of a class table can pass by it.

`Family.or` joins two families, so any number of them is still one family.
-/

namespace Utmost

/-- A test on machines and a halting decider correct for every machine that
    passes it. -/
structure Family (m n : Nat) [NeZero n] where
  test : TM m n → Bool
  decide : TM m n → Fin m → Tape n → Bool
  sound : ∀ M, test M = true → MachineDecidedBy M (decide M)

namespace Family

variable {m n : Nat} [NeZero n]

/-- The machines of either family, decided by the first whose test passes. -/
def or (F G : Family m n) : Family m n where
  test M := F.test M || G.test M
  decide M q t := if F.test M then F.decide M q t else G.decide M q t
  sound M h := by
    intro q t
    cases hF : F.test M with
    | true =>
      simp only [if_true]
      exact F.sound M hF q t
    | false =>
      rw [hF, Bool.false_or] at h
      simp only [Bool.false_eq_true, if_false]
      exact G.sound M h q t

end Family

end Utmost
