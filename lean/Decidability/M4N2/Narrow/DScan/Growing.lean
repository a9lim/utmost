import Decidability.M4N2.Narrow.DScan.Pass

/-!
# The same growing gap in opposite directions

The pass travels to the left on #49 and to the right on #48.
Both realize these word rules. Two passes send
`1 0^n 100 w` to `1 0^(n+1) 100 F(w)` when the inner pass
succeeds. The outer induction handles an arbitrary suffix and
the inner one follows an already finite sequence of passes.
-/

namespace Decidability.M4N2.Narrow.DScan.Growing

def block (n : Nat) (w : Word) := lead n (I :: O :: O :: w)

inductive Returns : Word → Word → Prop where
  | nil : Returns [] [I,O]
  | zero : Returns (O :: w) (I :: O :: w)
  | gap : Returns (I :: w) x → Returns (I :: O :: w) (O :: x)
  | triple : Returns (I :: I :: I :: w) (O :: I :: O :: O :: w)
  | endNil : Returns [I,I] [O,I,O,O,I,O]
  | endO : Returns [I,I,O] [O,I,O,O,I,O]
  | nested : Returns w x → Returns (block 0 w) (O :: I :: O :: O :: x)

inductive Ends : Word → Prop where
  | lone : Ends [I]
  | gap : Ends (I :: w) → Ends (I :: O :: w)
  | halt : Ends (I :: I :: O :: I :: w)
  | nested : Ends w → Ends (block 0 w)

inductive Finishes : Word → Prop where
  | stop : Ends w → Finishes w
  | next : Returns w x → Finishes x → Finishes w

variable {w x : Word}

theorem Returns.pad (p : Returns (I :: w) x) (n) : Returns (lead n w) (zeros n x) := by
  induction n with
  | zero => exact p
  | succ _ ih => exact Returns.gap ih

theorem Ends.pad (p : Ends (I :: w)) (n) : Ends (lead n w) := by
  induction n with
  | zero => exact p
  | succ _ ih => exact Ends.gap ih

theorem lift (p : Returns (I :: w) (O :: I :: O :: O :: x))
    (n) (g : Finishes (block (n+1) x)) : Finishes (lead n w) :=
  .next (p.pad n) (by
    rw [zeros_succ]
    exact .next .zero g)

theorem through (d : Finishes w) (n) : Finishes (block n w) := by
  induction d generalizing n with
  | stop p => exact .stop (Ends.pad p.nested n)
  | next p _ ih => exact lift p.nested n (ih _)

theorem blank : Finishes [] := .next .nil (.stop (.gap .lone))

theorem total (w : Word) : Finishes w ∧ ∀ n, Finishes (lead n w) := by
  match w with
  | [] => exact ⟨blank, fun n => .stop (Ends.lone.pad n)⟩
  | a :: v =>
    rcases bit a with rfl | rfl
    · exact ⟨.next .zero ((total v).2 1), fun n => by
        unfold lead
        rw [zeros_succ]
        exact (total v).2 (n+1)⟩
    · refine ⟨(total v).2 0, fun n => ?_⟩
      match v with
      | [] => exact lift .endNil n (through (.stop (.gap .lone)) _)
      | b :: u =>
        rcases bit b with rfl | rfl
        · match u with
          | [] => exact lift .endO n (through (.stop (.gap .lone)) _)
          | c :: t =>
            rcases bit c with rfl | rfl
            · exact through (total t).1 n
            · exact .stop (Ends.halt.pad n)
        · exact lift .triple n (through (total u).1 _)
termination_by w.length

end Decidability.M4N2.Narrow.DScan.Growing
