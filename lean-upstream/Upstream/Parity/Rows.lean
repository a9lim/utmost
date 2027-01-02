import Upstream.Parity.Build

/-!
# Reading a row of packets

The phase entering a row is arbitrary. The phase leaving it depends
on how many packets were printed. We use `Pass` for fragments of one
read, including fragments with open displacements at their ends.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity

open List Utmost
open UTMs.Binary13 (Cell Face Rule plain copies)

@[simp] theorem by_one (p : Bool) : advanceBy p 1 = !p := by rw [by_succ,by_zero]

theorem by_xor (p t : Bool) (n : ℕ) :
    advanceBy (p ^^ t) n = (advanceBy p n ^^ t) := by
  unfold advanceBy
  split <;> cases p <;> cases t <;> rfl

theorem by_twice (p : Bool) (n : ℕ) : advanceBy (advanceBy p n) n = p := by
  rw [← by_add,by_even _ (by omega)]

theorem by_base (p : Bool) (n : ℕ) : advanceBy p n = (p ^^ advanceBy false n) := by
  unfold advanceBy
  split <;> cases p <;> rfl

variable [fmt : Mode]
variable {A E : Type} {f : Rule A E} (D : Hardware f)

abbrev Row (A E : Type) := List (Cell A E)

def Pass (p : Bool) (i : Option E) (x : Row A E) (o : Option E) (y : Row A E) : Prop :=
  D.program.Flow p (D.fine i) (D.write x) (advanceBy p y.length) (D.fine o) (D.write y)

def Ready (p : Bool) (x : Row A E) := D.program.start p (D.write x)

namespace Pass

variable {D} {p : Bool} {i o e : Option E} {x y u v : Row A E}

theorem nil : Pass D p i [] i [] := by
  intro w hl hz
  refine ⟨[],w,by simp,hl,hz,?_⟩
  intro t ht
  simp only [Hardware.write_nil,length_nil,by_zero,nil_append,append_nil,Opt.runFor] at *
  exact ⟨ht,trivial⟩

theorem append (h : Pass D p i x e y) (g : Pass D (advanceBy p y.length) e u o v) :
    Pass D p i (x ++ u) o (y ++ v) := by
  rw [Pass, D.write_append, D.write_append, length_append, by_add]
  exact Program.Flow.append h g

theorem link (a : Face A) :
    Pass D p i [.normal a i o] o [f a p i] := by
  rw [Pass]
  simp only [Hardware.write_cons,Hardware.write_nil,append_nil,length_cons,length_nil]
  exact D.normal _ _ _ _ _ _ rfl

theorem plain (a : Face A) : Pass D p i [UTMs.Binary13.plain a] i [f a p i] := by
  rw [Pass]
  simp only [Hardware.write_cons,Hardware.write_nil,append_nil,length_cons,length_nil]
  exact D.normal _ _ _ _ _ _ (Nat.add_comm ..)

theorem train : Pass D p none (replicate D.r .grow) none
    (replicate D.r (UTMs.Binary13.plain .blank) ++ [UTMs.Binary13.plain .pad]) := by
  unfold Pass
  simp only [D.zero, D.write_rep, D.write_append, Hardware.write_cons, Hardware.write_nil,
    append_nil, length_append,length_replicate,length_cons,length_nil,by_succ,by_even _ D.evenR]
  exact D.train p

theorem many (a : Face A) (b : Cell A E) (h : ∀ p, f a p i = b) (n : ℕ) :
    Pass D p i (replicate n (UTMs.Binary13.plain a)) i (replicate n b) := by
  induction n generalizing p with
  | zero => exact nil
  | succ n ih =>
    rw [replicate_succ,replicate_succ]
    have ha := plain (D := D) (p := p) (i := i) a
    rw [h] at ha
    exact ha.append ih

theorem run (h : Pass D p none x none y) (hn : x ≠ []) :
    Opt.Reaches₁ tick (Ready D p x) (Ready D (advanceBy p y.length) y) := by
  rw [Pass,D.zero] at h
  exact h.run (D.neutral _) (D.positive hn)

end Pass

end Upstream.Parity
