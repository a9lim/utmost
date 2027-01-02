import Upstream.Parity.Special

/-!
# Windows into a row of identical packets

One read takes the last k slots of a packet and the first r-k of
the next. Each slot boundary has even parity, so a probe depends
only on the slot where it falls.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity

variable [fmt : Mode]

open List Utmost.M7N3
open UTMs.Binary13 (Cell Rule slot_le slot_lt wrap wrap_lt)

structure Aligned (S : Layout) (n : ℕ) (x : Word) : Prop where
  size : x.length = n*S.size
  edge : ∀ i, i ≤ n → phase x (i*S.size) = false

namespace Aligned

variable {S : Layout} {n : ℕ} {x : Word}

theorem of_last {ts : Word} (hl : (raw ts).length = n*S.size)
    (h : ∀ s, s < n → At ts (s*S.u+(S.u-1)) clear) : Aligned S n (raw ts) := by
  refine ⟨hl,?_⟩
  rintro (_|i) hi
  · rw [zero_mul]; rfl
  · have := S.pos
    have hh := (h i hi).end_even
    rw [show (i+1)*S.size = width*(i*S.u+(S.u-1)+1) by
      rw [Layout.size,Nat.mul_left_comm,Nat.succ_mul i]; congr 1; omega]
    exact hh

variable (R : Aligned S n x)

def rest (_ : Aligned S n x) (k : ℕ) := x.drop ((n-k)*S.size)
def window (R : Aligned S n x) (k : ℕ) := R.rest k ++ x.take ((S.r-k)*S.size)

variable {k : ℕ}

theorem rest_len (h : k ≤ n) : (R.rest k).length = k*S.size := by
  rw [rest,length_drop,R.size,Nat.sub_mul]
  have := slot_le (U := S.size) h
  omega

@[simp] theorem rest_zero : R.rest 0 = [] := by rw [rest,Nat.sub_zero,← R.size,drop_length]

@[simp] theorem rest_all : R.rest n = x := by rw [rest,Nat.sub_self,zero_mul,drop_zero]

theorem rest_even (k : ℕ) : parity (R.rest k) = false := by
  have he : parity x = false := by
    have h := R.edge n le_rfl
    rwa [phase,← R.size,take_length] at h
  rw [← take_append_drop ((n-k)*S.size) x,parity_append,
    ← phase,R.edge _ (Nat.sub_le ..),Bool.false_xor] at he
  exact he

theorem length (hk : k ≤ n) (hr : k ≤ S.r) (ht : S.r-k ≤ n) :
    (R.window k).length = S.span := by
  rw [window,length_append,R.rest_len hk,length_take_of_le (by rw [R.size]; exact slot_le ht),
    Nat.sub_mul]
  have := slot_le (U := S.size) hr
  unfold Layout.span
  omega

theorem even (ht : S.r-k ≤ n) : parity (R.window k) = false := by
  rw [window,parity_append,rest_even,← phase,R.edge _ ht]; rfl

theorem split (ht : S.r-k ≤ n) :
    R.rest k ++ x = R.window k ++ R.rest (n-(S.r-k)) := by
  rw [window,append_assoc,rest,rest,Nat.sub_sub_self ht,take_append_drop]

theorem read (hk : k ≤ n) (ht : S.r-k ≤ n)
    {s j : ℕ} (hs : s < S.r) (hj : j < S.size) (hp : 0 < j) :
    Parity.read (R.window k) (s*S.size+j) =
      Parity.read x (wrap n k s * S.size+j) := by
  have hl := R.rest_len hk
  unfold wrap
  split
  next h =>
    have hb : (s-k)*S.size+j < (S.r-k)*S.size :=
      slot_lt (j := 0) (by omega) hj
    rw [window,show s*S.size+j = (R.rest k).length+((s-k)*S.size+j) by
          rw [hl,← Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le h],
        read_right _ _ (pos_allowed (by omega)) (R.rest_even k)]
    have hh := read_left (x.take ((S.r-k)*S.size)) (x.drop ((S.r-k)*S.size))
      (show (s-k)*S.size+j < _ by
        rw [length_take_of_le (by rw [R.size]; exact slot_le ht)]
        exact hb)
    rw [take_append_drop] at hh
    exact hh.symm
  next h =>
    have hh := read_right (x.take ((n-k)*S.size)) (R.rest k)
      (i := s*S.size+j) (pos_allowed (by omega)) (R.edge _ (Nat.sub_le ..))
    rw [rest, take_append_drop, length_take_of_le (by rw [R.size]; exact slot_le (Nat.sub_le ..))] at hh
    rw [window,read_left _ _ (by rw [hl]; exact slot_lt (j := 0) (by omega) hj),
      Nat.add_mul,Nat.add_assoc]
    exact hh.symm

end Aligned

namespace Address

variable {S : Layout} {A E : Type} (K : Address S A E) (f : Rule A E)

theorem grow_aligned : Aligned S (S.r+1) (raw (K.packet f .grow)) := by
  refine Aligned.of_last ?_ (fun _ h => K.grow_last f h)
  rw [(K.shape f .grow).size,Layout.size,Nat.mul_left_comm (S.r+1) width]
  exact congrArg (width*·) S.units

theorem drain_aligned : Aligned S (S.r-1) (raw (K.packet f .drain)) := by
  refine Aligned.of_last ?_ (fun _ h => K.drain_last f h)
  rw [(K.shape f .drain).size,Layout.size,Nat.mul_left_comm (S.r-1) width,Nat.sub_mul,one_mul]
  change width*(S.u+2048+S.slots*S.u+(129*S.u-2048)) = _
  have := S.units
  rw [Nat.succ_mul S.r] at this
  have : S.u = 64*S.w := rfl
  have := S.wide
  exact congrArg (width*·) (by omega)

theorem window_trace {x y : Cell A E} {n k : ℕ} (p : Bool)
    (R : Aligned S n (raw (K.packet f x))) (hk : k ≤ n) (hr : k ≤ S.r) (ht : S.r-k ≤ n)
    (h : ∀ a : Site S, Site.Answer K f p x y (wrap n k a.slot*S.u+a.pos K) a) :
    Trace false ((Site.program K f).part p) (R.window k) (raw (K.packet f y)) := by
  apply sample (Site.probes K f p) S.positive (R.length hk hr ht) (K.length f _)
    ((R.even ht).trans (K.shape f y).even.symm)
  intro j hj
  let a := Site.atIndex S j
  have hs : a.slot < S.r := by have := a.range; have := S.slots_eq; omega
  have ha := Site.hit K f p _ _ _ (h a)
  change Parity.read (R.window k) (a.slot*S.size+a.within K f p) = _
  rw [R.read hk ht hs (a.bound K f p) (by have := a.space_left K f p; omega),Site.within,Layout.size,
    Nat.mul_left_comm _ width,← Nat.add_assoc,← Nat.mul_add,ha,
    show a.idx = j from Site.index (by omega)]

end Address

end Upstream.Parity
