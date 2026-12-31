import Decidability.M4N2.Narrow.N55.Contexts

/-!
# Removing blocks from #55's pass contexts

Removing 11 never increases the weight of the context (F costs
one, T costs two). This is the only recursive calculation that
needs control of its intermediate weights. Then 0 and 100 can
be dealt with directly.
-/

namespace Decidability.M4N2.Narrow.N55

open Ctx

inductive Base : Ctx → Prop where
  | x : Base x
  | y : Base y
  | F (p) : Base (F p)

theorem decompose (p) : ∃ n q, Base q ∧ p = stack n q := by
  induction p with
  | x => exact ⟨0, _, .x, rfl⟩
  | y => exact ⟨0, _, .y, rfl⟩
  | F p _ => exact ⟨0, _, .F p, rfl⟩
  | T _ h =>
    obtain ⟨n, q, b, rfl⟩ := h
    exact ⟨n+1, q, b, rfl⟩

theorem pair (p) : ∃ q, Pair p q ∧ wt q ≤ wt p := by
  generalize he : wt p = m
  induction m using Nat.strongRecOn generalizing p with
  | _ m prev =>
    obtain ⟨n, p, b, rfl⟩ := decompose p
    rw [wt_stack] at he
    cases b with
    | x =>
      cases n with
      | zero => exact ⟨_, pairX, Nat.zero_le _⟩
      | succ n =>
        rw [wt] at he
        obtain ⟨r, g, le⟩ := prev _ (by
          show wt (stack n (F y)) < m
          rw [wt_stack, wt, wt]; omega) (stack n (F y)) rfl
        rw [wt_stack, wt, wt] at le
        exact ⟨_, pairXT n g, by rw [wt]; omega⟩
    | y => exact ⟨_, pairYT n, Nat.zero_le _⟩
    | F p =>
      rw [wt] at he
      cases p with
      | x =>
        obtain ⟨_, g, le⟩ := prev _ (by show wt (stack n x) < m; rw [wt_stack]; omega)
          (stack n x) rfl
        rw [wt_stack] at le
        exact ⟨_, pairXF g, by omega⟩
      | y =>
        rw [wt] at he
        cases n with
        | zero => exact ⟨_, pairYF (n := 0) (pairY.tf pairX), by rw [wt, wt]; omega⟩
        | succ n =>
          obtain ⟨_, g, le⟩ := prev _ (by
            show wt (stack (n+1) x) < m
            rw [wt_stack, wt]; omega) (stack (n+1) x) rfl
          rw [wt_stack, wt] at le
          exact ⟨_, pairYF (pairY.tft n g), by rw [wt]; omega⟩
      | F p =>
        rw [wt] at he
        obtain ⟨q, h, le⟩ := prev _ (by show wt p < m; omega) p rfl
        cases n with
        | zero => exact ⟨_, h.ff, by rw [wt]; omega⟩
        | succ n =>
          obtain ⟨_, g, le'⟩ := prev _ (by
            show wt (stack n (F q)) < m
            rw [wt_stack, wt]; omega) (stack n (F q)) rfl
          rw [wt_stack, wt] at le'
          exact ⟨_, h.fft n g, by rw [wt]; omega⟩
      | T p =>
        rw [wt] at he
        obtain ⟨q, h, le⟩ := prev _ (by show wt p < m; omega) p rfl
        cases n with
        | zero =>
          obtain ⟨_, g, le'⟩ := prev _ (by show wt q < m; omega) q rfl
          exact ⟨_, h.tf g, by rw [wt]; omega⟩
        | succ n =>
          obtain ⟨_, g, le'⟩ := prev _ (by
            show wt (stack (n+1) q) < m
            rw [wt_stack]; omega) (stack (n+1) q) rfl
          rw [wt_stack] at le'
          exact ⟨_, h.tft n g, by rw [wt]; omega⟩

theorem zero (p) : ∃ q, Zero p q := by
  cases p with
  | x => exact ⟨T x, fun _ h => x0 h⟩
  | y => exact ⟨x, fun _ h => y0 h⟩
  | F p => exact ⟨_, zeroF p⟩
  | T p =>
    obtain ⟨_, h, _⟩ := pair p
    exact ⟨_, h.zeroT⟩

theorem block (p) : ∃ q, Block p q := by
  induction p with
  | x => exact ⟨T (F y), fun _ h => x100 h⟩
  | y => exact ⟨y, fun _ h => y100 h⟩
  | T _ h =>
    obtain ⟨_, g⟩ := h
    exact ⟨_, g.blockT⟩
  | F p _ =>
    obtain ⟨q, h⟩ := zero p
    obtain ⟨r, g⟩ := zero q
    have d : Double p r := fun _ u => h _ (g _ u)
    exact ⟨_, d.blockF⟩

theorem none_test (p) : Test p none := by
  induction p with
  | x | y => exact .stop
  | F _ h | T _ h => exact h

theorem ends {w} (h : f w = none) (p) : Test p w := by
  have g : t w = none := by rw [t, h]; rfl
  cases p with
  | x => exact Done.step (g := f) (by rw [h]; exact .stop)
  | y => exact Done.step (g := t) (by rw [g]; exact .stop)
  | F p => rw [Test, h]; exact none_test _
  | T p => rw [Test, g]; exact none_test _

theorem safe (w : Word) (p) : Test p (some w) := by
  match w with
  | [] => exact ends rfl p
  | a :: w =>
    rcases bit a with rfl | rfl
    · obtain ⟨q, h⟩ := zero p
      exact h (some w) (safe w q)
    · match w with
      | [] => exact ends rfl p
      | b :: w =>
        rcases bit b with rfl | rfl
        · match w with
          | [] => exact ends rfl p
          | c :: w =>
            rcases bit c with rfl | rfl
            · obtain ⟨q, h⟩ := block p
              exact h (some w) (safe w q)
            · exact ends rfl p
        · obtain ⟨q, h, _⟩ := pair p
          exact h (some w) (safe w q)

end Decidability.M4N2.Narrow.N55
