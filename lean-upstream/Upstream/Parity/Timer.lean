import Upstream.Parity.Insert
import Upstream.Parity.Shutdown
import UTMs.Binary13.Modulo

/-!
# Running the upstream parity controller

An insertion needs r ordinary packets between the new endpoints. A
timer, stored as ordinary records, allows the finite alphabet to be
chosen before r. The timer acts as a prefix XOR register by the upstream
`Controller.timer` theorem. One revolution both fills the new record and
restores the timer.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity.Timer

variable [fmt : Mode]

open List UTMs
open UTMs.Binary13 (Controller)
open UTMs.Binary13.Controller (data ticks ticks_succ ticks_length clock delay depth time_eq)
open UTMs.Binary14.Parity (scan)
open UTMs.Grill13 (encode scan_encode)
open Board

variable {σ α : Type} {C : Controller σ α} (D : Kit C.plan)

/-- Rotate one bit of the clock. In counting mode name the spare
according to that bit. In waiting mode simply advance the clock. -/
theorem rotation (s : σ) (xs : List α) (d : ℕ) {b : Bool} (u : Word)
    (h : u.length+1 = 2^d) :
    let a := data xs (encode d (b :: u))
    let a' := data xs (encode d (u ++ [b]))
    (∀ x bs, Runs D (.count s x) bs a (if b then .close s x else .count s x) (b::bs) a') ∧
    Runs D (.wait s) [] a (if b then .run s else .wait s) [] a' := by
  obtain ⟨ys,he,ht⟩ := Controller.timer (scan_encode d b u h) xs
  intro a a'
  change ys.map Controller.tick = a' at ht
  rw [← ht]
  constructor
  · intro x bs
    have hc := execute D (s := .count s x) rfl bs a
    change scan (C.plan.signal (.count s x)) false a = _ at he
    dsimp only at hc
    rw [he] at hc
    exact hc.trans (Board.add D (s := .emit s x b) (b := b) rfl bs _)
  · have hw := execute D (s := .wait s) rfl [] a
    change scan (C.plan.signal (.wait s)) false a = _ at he
    dsimp only at hw
    rw [he] at hw
    exact hw

/-- Run through n zeroes and the next one in either mode. -/
theorem segment (s : σ) (xs : List α) (d n : ℕ) (u : Word) (h : n+1+u.length = 2^d) :
    let w := encode d (ticks n ++ u)
    let w' := encode d (u ++ ticks n)
    (∀ x k, n+k = D.r → Runs D (.count s x) (replicate k false) (data xs w)
      (.wait s) [] (data (x::xs) w')) ∧
    Runs D (.wait s) [] (data xs w) (.run s) [] (data xs w') := by
  induction n generalizing u with
  | zero =>
    have hr := rotation D s xs d (b := true) u (by omega)
    refine ⟨?_,hr.2⟩
    intro x k hk
    have he : k = D.r := by omega
    subst k
    exact (hr.1 x _).trans (seal_record D (s := .close s x) (x := .inl x) rfl _)
  | succ n ih =>
    have hr := rotation D s xs d (b := false) (ticks n ++ u)
      (by rw [length_append,ticks_length]; omega)
    have hg := ih (u ++ [false]) (by simp; omega)
    dsimp only at hr hg ⊢
    rw [ticks_succ,cons_append]
    rw [append_assoc] at hr
    rw [append_assoc u [false]] at hg
    refine ⟨?_,hr.2.trans hg.2⟩
    intro x k hk
    have hi := hg.1 x (k+1) (by omega)
    rw [replicate_succ] at hi
    exact (hr.1 x _).trans hi

theorem insert (s : σ) (xs : List α) (x : α) :
    Runs D (.count s x) [] (data xs (clock D.r))
      (.run s) [] (data (x::xs) (clock D.r)) := by
  have hh := time_eq D.r
  have a := segment D s xs (depth D.r) D.r (ticks (delay D.r)) (by rw [ticks_length,hh])
  have b := segment D s (x::xs) (depth D.r) (delay D.r) (ticks D.r) (by rw [ticks_length]; omega)
  exact (a.1 x 0 rfl).trans b.2

def Step (s : σ) (xs : List α) (t : σ) (ys : List α) :=
  Runs D (.run s) [] (data xs (clock D.r)) (.run t) [] (data ys (clock D.r))

theorem step {s t : σ} {xs ys : List α} (hs : C.stop s = false)
    (he : C.step s xs = (t,ys)) : Step D s xs t ys := by
  have h := execute D (s := .run s) (by simp [Controller.plan,Controller.order,hs])
    [] (data xs (clock D.r))
  have g := C.data_scan s xs (clock D.r) false
  dsimp only at h g
  rw [g.1,g.2] at h
  rw [Controller.step] at he
  cases he
  change Runs D _ _ _ (C.advance s (scan (C.signal s) false xs).1) _ _ at h
  unfold Controller.advance at h
  cases hp : C.push s (scan (C.signal s) false xs).1 with
  | none => rw [hp] at h; exact h
  | some x =>
    rw [hp] at h
    exact h.trans (insert D _ _ _)

theorem halt (s : σ) (xs : List α) (hs : C.stop s = true) :
    Stops D (.run s) [] (data xs (clock D.r)) :=
  stop D (by simp [Controller.plan,Controller.order,hs]) [] _

end Upstream.Parity.Timer
