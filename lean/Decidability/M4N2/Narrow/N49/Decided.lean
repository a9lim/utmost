import Decidability.M4N2.Narrow.DScan.Decided

/-!
# #49 by stripping a growing gap

Write F for the pass from A on zero. Two passes send
`1 0^n 1 00 w` to `1 0^(n+1) 1 00 F(w)` when the inner pass
succeeds. The outer induction handles an arbitrary suffix and
the inner one follows an already finite sequence of passes.
-/

namespace Decidability.M4N2.Narrow.N49

open Utmost DScan

/-- Standard-format TM (4, 2): `0LB---_0RC1LC_1RD1LD_1LA0RD`. -/
def machine := DScan.machine O

theorem code_eq : machine.code = 831617313 := by decide +kernel

variable {w x : Word}

def block (n : Nat) (w : Word) := lead n (I :: O :: O :: w)

theorem triple : Pass O (I :: I :: I :: w) (O :: I :: O :: O :: w) :=
  fun r => ⟨11, by cases r <;> rfl⟩

theorem inner (w r) :
    Reaches machine (start (block 0 w) r) (start w (I :: I :: I :: O :: r)) :=
  ⟨4, rfl⟩

theorem nested (p : Pass O w x) : Pass O (block 0 w) (O :: I :: O :: O :: x) :=
  fun r => ((inner w r).trans (p _)).trans ⟨8, by cases r <;> rfl⟩

theorem lift (p : Pass O (I :: w) (O :: I :: O :: O :: x))
    (n) (g : Done O (block (n+1) x)) : Done O (lead n w) :=
  .next (p.lead n) (by
    rw [zeros_succ]
    exact .next passO g)

theorem through (d : Done O w) (n) : Done O (block n w) := by
  induction d generalizing n with
  | stop p =>
    have h : Stops O (block 0 _) := fun r => Rank.reaches_of_reaches (inner _ r) (p _)
    exact .stop (Stops.lead h n)
  | next p _ ih => exact lift (nested p) n (ih _)

theorem blank : Done O [] := .next passNil (.stop (stopI.lead 1))

theorem endNil : Pass O [I,I] [O,I,O,O,I,O] := fun r => ⟨15, by cases r <;> rfl⟩
theorem endO : Pass O [I,I,O] [O,I,O,O,I,O] := fun r => ⟨15, by cases r <;> rfl⟩

theorem total (w : Word) : Done O w ∧ ∀ n, Done O (lead n w) := by
  match w with
  | [] => exact ⟨blank, fun n => .stop (stopI.lead n)⟩
  | a :: v =>
    rcases bit a with rfl | rfl
    · exact ⟨.next passO ((total v).2 1), fun n => by
        unfold lead
        rw [zeros_succ]
        exact (total v).2 (n+1)⟩
    · refine ⟨(total v).2 0, fun n => ?_⟩
      match v with
      | [] => exact lift endNil n (through (.stop (stopI.lead 1)) _)
      | b :: u =>
        rcases bit b with rfl | rfl
        · match u with
          | [] => exact lift endO n (through (.stop (stopI.lead 1)) _)
          | c :: t =>
            rcases bit c with rfl | rfl
            · exact through (total t).1 n
            · exact .stop (stopIIOI.lead n)
        · exact lift triple n (through (total u).1 _)
termination_by w.length

def decider : Fin 4 → Tape 2 → Bool := decideWith (fun w => (total w).1)

theorem decided : MachineDecidedBy (TM.ofCode 4 2 831617313) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_of_done (fun w => (total w).1)

end Decidability.M4N2.Narrow.N49
