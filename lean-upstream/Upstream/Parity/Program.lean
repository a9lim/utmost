import Upstream.Parity.Encoding
import UTMs.Binary13.Device

/-!
# Two alternating programs

Both programs consume the same number of bits. At a packet boundary
the program about to run is a bit of information available to the decoder.
Every extra packet printed by a train toggles this bit downstream.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity

variable [fmt : Mode]

open List UTMs.Binary13 Utmost
open Utmost.M7N3 (parity)

structure Program where
  d : ℕ
  part : Bool → Word
  size : ∀ b, (part b).length = 2^d

namespace Program

variable (P : Program)

def start (b : Bool) (x : Word) : Utmost.M7N3.Queue := (P.part b ++ P.part (!b), x)

omit fmt in
theorem power (b : Bool) : (P.part b ++ P.part (!b)).length = 2^(P.d+1) := by
  rw [length_append, P.size, P.size, Nat.pow_succ, Nat.mul_two]

/-- Supply x at the front of the queue and emit y at the back. -/
def Read (b : Bool) (x : Word) (c : Bool) (y : Word) : Prop :=
  ∀ w, parity (x ++ w) = false → parity (w ++ y) = false ∧
    Opt.runFor tick x.length (P.start b (x ++ w)) = some (P.start c (w ++ y))

/-- The extra prefix u is carried into a read with length k.
Its contents are irrelevant. At length zero the read is aligned. -/
def Flow (b : Bool) (k : ℕ) (x : Word) (c : Bool) (l : ℕ) (y : Word) : Prop :=
  ∀ u : Word, u.length = k → parity u = false →
    ∃ a v : Word, u ++ x = a ++ v ∧ v.length = l ∧ parity v = false ∧ P.Read b a c y

variable {P} {a b c : Bool} {x y z u v : Word} {k l m : ℕ}

theorem one (h : Trace false (P.part b) x y) (hx : parity x = false)
    (hy : parity y = false) : P.Read b x (!b) y := by
  intro w hw
  rw [M7N3.parity_append, hx, Bool.false_xor] at hw
  refine ⟨by rw [M7N3.parity_append, hw, hy]; rfl, ?_⟩
  have g := h.run (P.part (!b)) (w := x ++ w) (v := w ++ y)
    (by rw [M7N3.parity_append,hx,hw]; rfl) (append_assoc ..) (.inl (by simp))
  rw [h.size] at g
  unfold start
  rw [Bool.not_not]
  exact g

theorem Read.append (h : P.Read a x b y) (g : P.Read b u c v) :
    P.Read a (x ++ u) c (y ++ v) := by
  intro w hw
  rw [append_assoc] at hw
  obtain ⟨hw',hr⟩ := h (u ++ w) hw
  rw [append_assoc] at hw' hr
  obtain ⟨hw'',hr'⟩ := g (w ++ y) hw'
  rw [append_assoc] at hw'' hr'
  refine ⟨hw'', ?_⟩
  rw [length_append,append_assoc,Opt.runFor_add,hr]
  exact hr'

theorem Read.aligned (h : P.Read b x c y) : P.Flow b 0 x c 0 y := by
  intro u hu _
  have := eq_nil_of_length_eq_zero hu
  subst u
  exact ⟨x, [], by simp, rfl, rfl, h⟩

theorem Flow.append (h : P.Flow a k x b l y) (g : P.Flow b l u c m v) :
    P.Flow a k (x ++ u) c m (y ++ v) := by
  intro w hw hz
  obtain ⟨i,p,he,hp,hz',hr⟩ := h w hw hz
  obtain ⟨j,q,he',hq,hz'',hr'⟩ := g p hp hz'
  exact ⟨i ++ j,q,by rw [← append_assoc,he,append_assoc,he',append_assoc],hq,hz'',hr.append hr'⟩

theorem Flow.run (h : P.Flow b 0 x c 0 y) (hx : parity x = false) (hn : x ≠ []) :
    Opt.Reaches₁ tick (P.start b x) (P.start c y) := by
  obtain ⟨i,p,he,hp,_,hr⟩ := h [] rfl rfl
  rw [nil_append, eq_nil_of_length_eq_zero hp, append_nil] at he
  subst i
  have hh := (hr [] (by rwa [append_nil])).2
  rw [append_nil,nil_append] at hh
  exact ⟨x.length-1, by rw [Nat.sub_add_cancel (length_pos_of_ne_nil hn)]; exact hh⟩

end Program

variable {A E : Type}

/-- Interface to the packet compiler. Fine displacements carry local
messages, while the program phase is visible to an entire row. -/
structure Hardware (f : Rule A E) where
  program : Program
  r : ℕ
  evenR : r % 2 = 0
  fine : Option E → ℕ
  zero : fine none = 0
  word : Cell A E → Word
  even : ∀ x, parity (word x) = false
  nonempty : ∀ x, word x ≠ []
  normal : ∀ b x e i o e', fine e + fine o = fine i + fine e' →
    program.Flow b (fine e) (word (.normal x i o)) (!b) (fine e') (word (f x b e))
  train : ∀ b, program.Flow b 0 (copies r (word .grow)) (!b) 0
    (copies r (word (plain .blank)) ++ word (plain .pad))
  stop : ∀ b n, Opt.Halts tick (program.start b (copies n (word .drain)))

namespace Hardware

variable {f : Rule A E} (D : Hardware f)

def write (xs : List (Cell A E)) : Word := xs.flatMap D.word

@[simp] theorem write_nil : D.write [] = [] := rfl
@[simp] theorem write_cons (x : Cell A E) (xs) :
    D.write (x :: xs) = D.word x ++ D.write xs := rfl
@[simp] theorem write_append (xs ys) : D.write (xs ++ ys) = D.write xs ++ D.write ys :=
  flatMap_append
@[simp] theorem write_rep (n : ℕ) (x : Cell A E) :
    D.write (replicate n x) = copies n (D.word x) := flatMap_replicate

theorem neutral (xs) : parity (D.write xs) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [write_cons, M7N3.parity_append, D.even, ih]; rfl

theorem positive {xs} (h : xs ≠ []) : D.write xs ≠ [] := by
  cases xs with
  | nil => contradiction
  | cons x xs => simp [D.nonempty]

end Hardware

end Upstream.Parity
