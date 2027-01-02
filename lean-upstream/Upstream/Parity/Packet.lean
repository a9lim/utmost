import Upstream.Parity.Marks

/-!
# Packet format

The entire middle field is common to all packets. Each of its units is
printed by sampling half a clean unit. Only the two control fields depend
on the result of the lookup.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity.Address

variable [fmt : Mode]

open List Utmost.M7N3
open UTMs.Binary13 (Cell Face Rule plain slot_le)

variable {S : Layout} {A E : Type} (K : Address S A E) (f : Rule A E)

def ink (i : ℕ) := K.mark f (i/S.u+1) (i%S.u)
def body := strip (S.slots*S.u) (K.ink f)

def packet (x : Cell A E) := K.pre x ++ K.body f ++ K.post x

theorem body_shape : Shape (K.body f) (S.slots*S.u) (S.slots*S.u) := strip_shape _ _

theorem shape (x : Cell A E) : Shape (K.packet f x)
    (K.start x + S.slots*S.u + K.finish x) ((S.r+1)*S.u) :=
  (((K.pre_shape x).append (K.body_shape f)).append (K.post_shape x)).cast rfl S.units

theorem length (x : Cell A E) : (K.packet f x).length = S.count := (K.shape f x).count

theorem even (x : Cell A E) : parity (raw (K.packet f x)) = false := by
  rw [(K.shape f x).even]

theorem positive (x : Cell A E) : raw (K.packet f x) ≠ [] := by
  have h := K.length f x
  have := S.positive
  generalize K.packet f x = w at *
  cases w with
  | nil => simp at h; omega
  | cons b w => rcases fmt with _ | (_ | _) <;> cases b <;> exact List.cons_ne_nil _ _

theorem pre_phase (x : Cell A E) {j : ℕ} (hj : j < S.front) :
    signature (K.packet f x) (j+1) = K.answerAt false j x := by
  rw [packet,append_assoc,signature_left _ _ (by rw [(K.pre_shape _).count]; exact hj)]
  rfl

theorem post_phase (x : Cell A E) (j : ℕ) :
    signature (K.packet f x) (S.front+S.middle+j+1) = K.answerAt true j x := by
  rw [packet,append_assoc,Nat.add_assoc,Nat.add_assoc,Layout.front,
    (K.pre_shape x).skip _ (by omega),Layout.middle,(K.body_shape f).skip _ (by omega)]
  rfl

theorem middle_phase (x : Cell A E) {j : ℕ} (hj : j < S.middle) :
    signature (K.packet f x) (S.front+j+1) = signature (K.body f) (j+1) := by
  rw [packet,append_assoc,Nat.add_assoc,Layout.front,(K.pre_shape x).skip _ (by omega),
    signature_left _ _ (by rw [(K.body_shape f).count]; exact hj)]

theorem inside (x : Cell A E) {s t : ℕ} (hs : 1 ≤ s) (hu : s ≤ S.slots) (ht : t < S.u) :
    At (K.packet f x) (K.start x+((s-1)*S.u+t)) (K.mark f s t) := by
  have hi : (s-1)*S.u+t < S.slots*S.u :=
    UTMs.Binary13.slot_lt (j := 0) (by omega) ht
  have he : K.ink f ((s-1)*S.u+t) = K.mark f s t := by
    have := S.pos
    unfold ink
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht, Nat.mul_comm (s-1),
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, Nat.add_zero, Nat.sub_add_cancel hs]
  have h := strip_at (K.ink f) hi
  rw [he] at h
  exact (h.right (K.pre_shape x)).left _

theorem ordinary (x : Face A) (e i o : Option E) {s t : ℕ}
    (hs : 1 ≤ s) (hu : s ≤ S.slots) (hl : S.w ≤ t) (ht : t < S.u) :
    At (K.packet f (.normal x i o)) (s*S.u+t-K.fine e) (K.mark f s (t-K.delta x e)) := by
  have : 4*K.delta x e ≤ S.w := K.high x e
  apply (K.inside f _ hs hu (by omega : t-K.delta x e < S.u)).cast
  have hh := slot_le (U := S.u) hs
  rw [start,Nat.sub_mul,one_mul]
  rw [one_mul] at hh
  unfold delta at *
  omega

theorem normal_length (x : Face A) (e i o e' : Option E)
    (h : K.fine e + K.fine o = K.fine i + K.fine e') :
    width*K.fine e + (raw (K.packet f (.normal x i o))).length = S.span + width*K.fine e' := by
  have := K.post_length x i o
  have := S.units
  rw [(K.shape f _).size,start,Layout.span,Layout.size,Nat.mul_left_comm S.r width]
  rw [Nat.succ_mul S.r] at this
  rw [← Nat.mul_add,← Nat.mul_add]
  congr 1; omega

theorem boundary (x : Face A) (i o e' : Option E) :
    phase (raw (K.packet f (.normal x i o)))
      ((raw (K.packet f (.normal x i o))).length-width*K.fine e') = false := by
  let j := K.finish (.normal x i o)-K.fine e'-1
  have ha := K.post_length x i o
  have hb := K.shrink_le x i o
  have := K.high x i
  have := K.fine_bound e'
  have := S.wide
  have hu : S.u = 64*S.w := rfl
  have hl : 7*K.shrink x i o ≤ j := by unfold j; omega
  have hh : j < K.finish (.normal x i o) := by unfold j; omega
  have g := ((K.post_end x i o hl hh).right ((K.pre_shape (.normal x i o)).append (K.body_shape f))).end_even
  rw [(K.shape f _).size,show
    width*(K.start (.normal x i o)+S.slots*S.u+K.finish (.normal x i o))-width*K.fine e' =
    width*(K.start (.normal x i o)+S.slots*S.u+j+1) by rw [← Nat.mul_sub]; congr 1; unfold j; omega]
  exact g

end Upstream.Parity.Address
