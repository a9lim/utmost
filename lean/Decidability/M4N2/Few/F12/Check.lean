import Decidability.M4N2.Few.F12.Scan

/-!
# Computing the exact successor at a growth step

Each recursive call in the scan lowers the mass by at least one.
An extra unit of fuel therefore suffices for all the leaves.
-/

namespace Decidability.M4N2.Few.F12

open Cmd Out

def read : Nat → Stack → Out
  | 0, _ | _, [] | _, [_] => done
  | _+1, T :: R :: k => three (T :: k)
  | n+1, T :: T :: k => push (read n k)
  | n+1, R :: R :: k =>
    match read n k with
    | done => done
    | three t => four (T :: R :: t)
    | four t => one (read n (triple t))
  | n+1, R :: T :: k =>
    match read n k with
    | done => done
    | three t => four (T :: T :: t)
    | four t =>
      match read n (pair t) with
      | done => done
      | three v => four (T :: v)
      | four v => one (read n (pair v))

theorem Scan.read_eq {k u} (p : Scan k u) (n) (lt : mass k < n) :
    read n k = u := by
  induction p generalizing n with
  | nil => cases n <;> rfl
  | @single d => cases n <;> cases d <;> rfl
  | tr => cases n with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ => rfl
  | @last k d g ih =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ n =>
      cases d <;> simp only [mass] at lt <;> rw [read, ih n (by omega)] <;> rfl
  | tt g ih | rt3 g ih | rr3 g ih =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ n =>
      simp only [mass] at lt
      rw [read, ih n (by omega)] <;> rfl
  | rr4 g j ih jh | rt4end g j ih jh | rt43 g j ih jh =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ n =>
      have e := g.cost
      simp only [Cost, mass] at e lt
      rw [read, ih n (by omega)]
      dsimp only
      rw [jh n (by simp only [mass]; omega)]
  | rt44 g j p ih jh ph =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ n =>
      have e := g.cost
      have f := j.cost
      simp only [Cost, mass] at e f lt
      rw [read, ih n (by omega)]
      dsimp only
      rw [jh n (by simp only [mass]; omega)]
      dsimp only
      rw [ph n (by simp only [mass]; omega)]

def scan (k) := read (mass k + 1) k

theorem scan_iff {k u} : scan k = u ↔ Scan k u := by
  constructor
  · intro h
    obtain ⟨v, p⟩ := total k
    unfold scan at h
    rw [p.read_eq _ (Nat.lt_succ_self _)] at h
    exact h ▸ p
  · intro p
    exact p.read_eq _ (Nat.lt_succ_self _)

def grow (k : Stack) : Option Stack :=
  match scan k with
  | four t =>
    match scan (triple t) with
    | three u => some u
    | _ => none
  | _ => none

theorem grow_iff {k u} : grow k = some u ↔ Next u k := by
  constructor
  · unfold grow
    split
    · next g =>
        split
        · next h => intro e; cases e; exact .mk (scan_iff.mp g) (scan_iff.mp h)
        · intro h; cases h
    · intro h; cases h
  · rintro ⟨g, h⟩
    unfold grow
    rw [scan_iff.mpr g]
    dsimp only
    rw [scan_iff.mpr h]

end Decidability.M4N2.Few.F12
