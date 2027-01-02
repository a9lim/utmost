import Upstream.Parity.Strip
import UTMs.Binary13.Scale

/-!
# Dimensions and addresses of packets

A slot holds 64w units. One of the two programs consumes r slots and
prints the token count of r+1 slots. The tape length of that output
depends on how many of the tokens are short. Taking w and r to be
powers of two suffices for the cyclic command encoder.

A normal packet shifts the start of the common lookup table by its
letter address. The displacement on arrival adds a second address.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity

variable [fmt : Mode]

open UTMs.Binary13 (Face Cell Rule plain)

structure Layout where
  w : ℕ
  r : ℕ
  d : ℕ
  wide : 100000 ≤ w
  room : 30000*rate*w < r
  even : r%2 = 0
  power : r*(width*(64*w)) = 2^d

namespace Layout

section

variable (S : Layout)

def u := 64*S.w
def size := width*S.u
def span := S.r*S.size
def slots := S.r-131
def front := rate*S.u
def middle := rate*(S.slots*S.u)
def back := rate*(131*S.u)
def count := rate*((S.r+1)*S.u)

theorem large : 200 < S.r := by
  have := S.wide
  have h := S.room
  rcases rates with hr | hr | hr <;> rw [hr] at h <;> omega
theorem pos : 0 < S.u := by unfold u; have := S.wide; omega
theorem positive : 0 < S.count := by
  exact Nat.mul_pos rate_pos (Nat.mul_pos (Nat.succ_pos _) S.pos)
theorem span_eq : S.span = 2^S.d := S.power
theorem slots_eq : S.slots + 131 = S.r := by unfold slots; have := S.large; omega

theorem units : S.u+S.slots*S.u+131*S.u = (S.r+1)*S.u := by
  have h := congrArg (· * S.u) S.slots_eq
  rw [Nat.add_mul] at h
  rw [Nat.succ_mul S.r]
  omega

theorem parts : S.count = S.front+S.middle+S.back := by
  rw [count,← S.units,front,middle,back,Nat.mul_add,Nat.mul_add]

end

def exponent := match fmt with
  | .short => 32
  | .guarded .twelve => 34
  | .guarded .eleven => 35

def scale := match fmt with
  | .guarded .eleven => 2097152
  | _ => 1048576

theorem factor : 2^exponent = scale * width * 64 := by rcases fmt with _ | (_ | _) <;> rfl

def pick (n : ℕ) : { S : Layout // n ≤ S.w } := by
  let k := Nat.clog 2 (100000+n)
  let w := 2^k
  have h : 100000+n ≤ w := Nat.le_pow_clog (by decide) _
  have hr : 30000*rate < scale := by rcases fmt with _ | (_ | _) <;> decide
  have he : scale%2 = 0 := by rcases fmt with _ | (_ | _) <;> rfl
  refine ⟨⟨w,scale*w,k+k+exponent,by omega,Nat.mul_lt_mul_of_pos_right hr (by omega),
    by rw [Nat.mul_mod,he,Nat.zero_mul],?_⟩,show n ≤ w by omega⟩
  rw [Nat.pow_add,Nat.pow_add,factor]
  unfold w
  ring

end Layout

/-- A list covering the alphabet, with no restriction on duplicates. -/
class Listing (T : Type) where
  elems : List T
  mem : ∀ t : T, t ∈ elems

structure Address (S : Layout) (A E : Type) where
  base : Face A → ℕ
  fine : Option E → ℕ
  blank : base .blank = 4096
  pad : base .pad = 4097
  zero : fine none = 0
  low : ∀ x, 4096 ≤ base x
  high : ∀ x e, 4*(base x+fine e) ≤ S.w
  read : ℕ → Face A × Option E
  recover : ∀ x e, read (base x + fine e) = (x,e)

namespace Address

variable {S : Layout} {A E : Type} (K : Address S A E)

def delta (x : Face A) (e : Option E) := K.base x + K.fine e

theorem base_bound (x : Face A) : 4*K.base x ≤ S.w := by
  simpa only [K.zero, Nat.add_zero] using K.high x none

theorem fine_bound (e : Option E) : 4*K.fine e ≤ S.w := by
  have := K.high .blank e
  omega

theorem unique (x : Face A) (e : Option E) (y : Face A) (g : Option E)
    (h : K.base x + K.fine e = K.base y + K.fine g) : x = y ∧ e = g :=
  Prod.mk.inj ((K.recover x e).symm.trans ((congrArg K.read h).trans (K.recover y g)))

section
open Listing

private def rank (T : Type) [Listing T] [DecidableEq T] : Option T → ℕ
  | none => 0
  | some x => elems.idxOf x + 1

private def unrank (T : Type) [Listing T] : ℕ → Option T
  | 0 => none
  | i+1 => elems[i]?

omit fmt in
private theorem top {T : Type} [Listing T] [DecidableEq T] (x : Option T) :
    rank T x < (elems (T := T)).length + 1 := by
  cases x with
  | none => exact Nat.succ_pos _
  | some x => exact Nat.succ_lt_succ (List.idxOf_lt_length_iff.mpr (mem x))

omit fmt in
private theorem left_inverse {T : Type} [Listing T] [DecidableEq T] (x : Option T) :
    unrank T (rank T x) = x := by
  cases x with
  | none => rfl
  | some x => exact List.getElem?_idxOf (mem x)

private def value : Face A → Option A
  | .letter x => some x
  | _ => none

private def extra : Face A → ℕ
  | .pad => 1
  | _ => 0

private def decode (A : Type) [Listing A] (i j : ℕ) : Face A :=
  match unrank A i with
  | some x => .letter x
  | none => if j = 0 then .blank else .pad

/-- The low bit separates blank and pad. In the remaining bits,
the quotient and remainder by m encode a letter and a message. -/
def choose (A E : Type) [Listing A] [Listing E] [DecidableEq A] [DecidableEq E] :
    Σ S : Layout, Address S A E := by
  let m := (elems (T := E)).length+1
  let n := (elems (T := A)).length
  obtain ⟨S,h⟩ := Layout.pick (4*(4097+2*(m*n + m)))
  have hb (x : Face A) : extra x ≤ 1 := by cases x <;> simp [extra]
  refine ⟨S,⟨fun x => 4096 + 2*(m*rank A (value x)) + extra x,
    fun e => 2*rank E e,?_,?_,rfl,?_,?_,
    fun i => (decode A ((i-4096)/2/m) (i%2), unrank E ((i-4096)/2%m)),?_⟩⟩
  · simp [value,rank,extra]
  · simp [value,rank,extra]
  · intros; omega
  · intro x e
    have : m*rank A (value x) ≤ m*n := Nat.mul_le_mul_left m (Nat.le_of_lt_succ (top (value x)))
    have : rank E e < m := top _
    have := hb x
    omega
  · intro x e
    have := hb x
    have he : rank E e < m := top _
    let i := 4096 + 2*(m*rank A (value x)) + extra x + 2*rank E e
    have hi : (i-4096)/2 = m*rank A (value x) + rank E e := by unfold i; omega
    have hj : i%2 = extra x := by unfold i; omega
    change (decode A ((i-4096)/2/m) (i%2), unrank E ((i-4096)/2%m)) = _
    rw [hi,hj,Nat.mul_add_div (by omega),Nat.div_eq_of_lt he,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt he,left_inverse,decode,left_inverse]
    cases x <;> rfl

end
end Address

end Upstream.Parity
