import Decidability.M4N2.Narrow.N54.Tape

/-!
# A growing family of #54

A return at the left frontier commutes with prepending `10000`.
Starting with k such blocks followed by seven zeros, a 1 and any
suffix, four returns add two more blocks and insert 00 after the 1.
-/

namespace Decidability.M4N2.Narrow.N54

open Utmost Out

inductive Visit : Word → Word → Prop where
  | b : Scan w (b x) → Visit w (R (R x))
  | c : Scan w (c x) → Visit w (M x)

variable {w x : Word}

theorem Visit.lift (p : Visit w x) : Visit (M w) (M x) := by
  cases p with
  | b h | c h => exact .c (.ib (.two (.two h)))

theorem Visit.prefix (p : Visit w x) (k) : Visit (blocks k w) (blocks k x) := by
  induction k with
  | zero => exact p
  | succ _ h => exact h.lift

theorem Visit.sound (p : Visit w x) :
    Reaches machine (step machine (front w)) (front x) := by
  have g : Reaches machine (step machine (front w)) (start [I] (Z w)) := ⟨2, rfl⟩
  cases p with
  | b h | c h =>
    exact g.trans (Reaches.trans (h.two.sound [I]) ⟨1, rfl⟩)

theorem Visit.full (p : Visit w x) : Reaches machine (front w) (front x) :=
  Reaches.trans ⟨1, rfl⟩ p.sound

theorem Scan.twice (p : Scan w (b x)) (k) :
    Reaches machine (step machine (front (blocks k w))) (front (blocks (k+1) (Z x))) := by
  have q : Visit (R (R x)) (M (Z x)) := .c (.ib .base)
  rw [← blocks_M]
  exact ((Visit.b p).prefix k).sound.trans (q.prefix k).full

def mark (v : Word) := Z (Z (T (I :: v)))

theorem glide (k v) :
    Reaches machine (step machine (front (blocks k (mark v))))
      (front (blocks (k+2) (mark (Z v)))) := by
  have p : Scan (mark v) (b (R (R (R (O :: v))))) := .two (.two (.two .base))
  have g : Scan (Z (R (R (R (O :: v))))) (b (Z (T (I :: Z v)))) := .two (.ib .base)
  refine (p.twice k).trans (Reaches.trans ?_ (g.twice (k+1)))
  exact ⟨1, rfl⟩

theorem stripe_mark (k v) : stripe (blocks k (mark v)) = true := by
  induction k with
  | zero => rfl
  | succ k h => exact h

theorem stripe_spec (w) (h : stripe w = true) : ∃ k v, w = blocks k (mark v) := by
  induction w using stripe.induct with
  | case1 _ ih =>
    obtain ⟨k, v, rfl⟩ := ih h
    exact ⟨k+1, v, rfl⟩
  | case2 v => exact ⟨0, v, rfl⟩
  | case3 => simp_all [stripe]

theorem loop_runs (n k v) :
    (run machine n (front (blocks k (mark v)))).isHalted = false := by
  induction n generalizing k v with
  | zero => rfl
  | succ n ih =>
    rw [run]
    obtain ⟨m, hm⟩ := glide k v
    have a := ih (k+2) (Z v)
    rw [← hm, ← run_add, Nat.add_comm, run_add] at a
    cases e : run machine n (step machine (front (blocks k (mark v)))) with
    | running => rfl
    | halted => rw [e, run_halted] at a; contradiction

theorem escape_runs (n l) : (run machine n (start l [])).isHalted = false := by
  match n with
  | 0 | 1 => rfl
  | n+2 => exact escape_runs n (I :: O :: l)

theorem perpetual_sound (q t) (h : perpetual q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l, i, r⟩ := t
  simp only [perpetual, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  rintro ⟨n, hn⟩
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, a⟩
  · exact Bool.false_ne_true ((escape_runs n l).symm.trans hn)
  · obtain ⟨k, v, rfl⟩ := stripe_spec _ a
    exact Bool.false_ne_true ((loop_runs n k v).symm.trans hn)

end Decidability.M4N2.Narrow.N54
