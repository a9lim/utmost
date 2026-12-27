import Utmost.CounterQueue

/-!
# Reading a finite prefix of the packet queue

A step of a counter queue (`Utmost/CounterQueue.lean`) removes the first
packet and appends what it writes, so a run is easiest to describe a stretch
of packets at a time. `Pass T q u v r` says: read in order from the counter
`q`, the packets `u` append the packets `v` and leave the counter at `r`.
Nothing in it mentions the rest of the queue, so passes compose
(`Pass.append`), and a pass over a prefix of the queue is a run of the table
(`Pass.run`, `Pass.reach`); over the whole queue it is one turn of the queue
(`Pass.cycle`, `Pass.turn`).

From `UTMs/Binary14/Pass.lean` of `haskallcurry/UTMs`.
-/

namespace Utmost.CounterQueue

open List

variable {α : Type}

/-- Read from the counter `q`, the packets `u` append the packets `v` and
    leave the counter at `r`. -/
inductive Pass (T : Table α) : Nat → List α → List α → Nat → Prop
  | nil (q : Nat) : Pass T q [] [] q
  | cons {q r : Nat} (x : α) {xs ys : List α} :
      Pass T (advance q (T.move x)) xs ys r →
      Pass T q (x :: xs) (T.out x q ++ ys) r

namespace Pass

variable {T : Table α} {q r s : Nat} {u v u' v' : List α}

theorem single (T : Table α) (x : α) (q : Nat) :
    Pass T q [x] (T.out x q) (advance q (T.move x)) := by
  simpa only [append_nil] using (cons (T := T) (q := q) x (nil _))

theorem append (h : Pass T q u v r) (g : Pass T r u' v' s) :
    Pass T q (u ++ u') (v ++ v') s := by
  induction h with
  | nil => exact g
  | cons x _ ih => rw [cons_append, append_assoc]; exact cons x (ih g)

/-- A pass over a non-empty prefix of the queue is a run of at least one
    step: the prefix is gone and what it wrote is at the back. -/
theorem run (h : Pass T q u v r) (xs : List α) (hu : u ≠ []) :
    Opt.Reaches₁ T.tick ⟨q, u ++ xs⟩ ⟨r, xs ++ v⟩ := by
  induction h generalizing xs with
  | nil => contradiction
  | @cons q r x u v h ih =>
    cases u with
    | nil =>
      cases h
      rw [append_nil]
      exact .single rfl
    | cons a u =>
      have t := ih (xs ++ T.out x q) (by simp)
      rw [append_assoc] at t
      have hs : T.tick ⟨q, (x :: a :: u) ++ xs⟩ =
          some ⟨advance q (T.move x), (a :: u) ++ (xs ++ T.out x q)⟩ := by
        show some (⟨advance q (T.move x), ((a :: u) ++ xs) ++ T.out x q⟩ : Cfg α) = _
        rw [append_assoc]
      exact .head hs t.to_reaches

theorem reach (h : Pass T q u v r) (xs : List α) :
    Opt.Reaches T.tick ⟨q, u ++ xs⟩ ⟨r, xs ++ v⟩ := by
  by_cases hu : u = []
  · subst u; cases h; rw [append_nil]; exact .refl _ _
  · exact (h.run xs hu).to_reaches

/-- A pass over the whole queue, not empty: one turn of the queue. -/
theorem cycle (h : Pass T q u v r) (hu : u ≠ []) :
    Opt.Reaches₁ T.tick ⟨q, u⟩ ⟨r, v⟩ := by
  simpa only [append_nil, nil_append] using h.run [] hu

theorem turn (h : Pass T q u v r) :
    Opt.Reaches T.tick ⟨q, u⟩ ⟨r, v⟩ := by
  simpa only [append_nil, nil_append] using h.reach []

end Pass

end Utmost.CounterQueue
