import Upstream.Parity.Guard

/-!
# Variable length fields

A normal packet selects a letter by lengthening its left field. Its
right field pays back that length and adjusts the local displacement.
The two special packets use the same token budget. The grower has
plain outer fields, the drain has guarded ones.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity

variable [fmt : Mode]

open List
open UTMs.Binary13 (Cell Face Rule plain copies copies_succ' copies_add)

def field (piece : Word) (n i : ℕ) := copies i piece ++ ground (n-8*i)

theorem change {p : Word} {k a n j : ℕ} (h : Shape p k 8) (ha : 8*(a+1) ≤ n)
    (ht : signature (field p n a) (j+1) ≠ signature (field p n (a+1)) (j+1)) :
    batch*a ≤ j ∧ j < batch*a+batch := by
  let z := n-8*(a+1)
  have he : n-8*a = z+8 := by unfold z; omega
  have ground_eq : ground (z+8) = ground 8 ++ ground z := by
    have hg (i : ℕ) : ground (i+8) = ground 8 ++ ground i := by
      induction i with
      | zero => rw [show ground 0 = [] from rfl,append_nil]
      | succ i ih =>
        rw [show ground (i+1+8) = ground (i+8) ++ unit clear from rfl,ih,append_assoc]
        rfl
    exact hg z
  have g := h.many a
  rw [field,field,he,ground_eq,copies_succ',← append_assoc] at ht
  have hc : rate*(a*8) = batch*a := by unfold batch; ring
  by_cases hl : j < batch*a
  · rw [append_assoc,append_assoc,signature_left _ _ (by rw [g.count]; omega),
      signature_left _ _ (by rw [g.count]; omega)] at ht
    contradiction
  by_contra hb
  let t := j+1-(batch*a+batch)
  have hp : 0 < t := by unfold t; omega
  have he' : rate*(a*8+8) = batch*a+batch := by unfold batch; ring
  rw [show j+1 = rate*(a*8+8)+t by unfold t; omega,
    (g.append (ground_shape 8)).skip _ hp,(g.append h).skip _ hp] at ht
  exact ht rfl

namespace Address

variable {S : Layout} {A E : Type} (K : Address S A E)

def shrink (x : Face A) (i o : Option E) := S.u+K.base x+K.fine i-K.fine o

def pre : Cell A E → Word
  | .normal x _ _ => field long S.u (K.base x)
  | .grow => ground S.u
  | .drain => S.head

def post : Cell A E → Word
  | .normal x i o => field short (131*S.u) (K.shrink x i o)
  | .grow => ground (131*S.u)
  | .drain => S.tail

def start : Cell A E → ℕ
  | .normal x _ _ => S.u+K.base x
  | .grow => S.u
  | .drain => S.u+2048

def finish : Cell A E → ℕ
  | .normal x i o => 131*S.u-K.shrink x i o
  | .grow => 131*S.u
  | .drain => 129*S.u-2048

def answerAt (back : Bool) (j : ℕ) (x : Cell A E) :=
  signature (if back then K.post x else K.pre x) (j+1)

theorem pre_shape (x : Cell A E) : Shape (K.pre x) (K.start x) S.u := by
  cases x with
  | grow => exact ground_shape _
  | drain => exact S.head_shape
  | normal x i o =>
    have := K.base_bound x
    rw [pre,start,field]
    apply ((long_shape.many _).append (ground_shape _)).cast
    all_goals have hu : S.u = 64*S.w := rfl; omega

theorem shrink_le (x : Face A) (i o : Option E) : K.shrink x i o ≤ 65*S.w := by
  have := K.high x i
  unfold shrink Layout.u
  omega

theorem post_shape (x : Cell A E) : Shape (K.post x) (K.finish x) (131*S.u) := by
  cases x with
  | grow => exact ground_shape _
  | drain => exact S.tail_shape
  | normal x i o =>
    have := K.shrink_le x i o
    change Shape (field short (131*S.u) (K.shrink x i o)) (131*S.u-K.shrink x i o) _
    rw [field]
    apply ((short_shape.many _).append (ground_shape _)).cast
    all_goals have hu : S.u = 64*S.w := rfl; omega

theorem post_length (x : Face A) (i o : Option E) :
    K.finish (.normal x i o) + (K.base x + K.fine i) = 130*S.u + K.fine o := by
  have := K.high x i
  have := K.fine_bound o
  change 131*S.u-K.shrink x i o+_ = _
  rw [shrink]
  have hu : S.u = 64*S.w := rfl
  omega

theorem post_end (x : Face A) (i o : Option E) {j : ℕ} (h : 7*K.shrink x i o ≤ j)
    (hj : j < K.finish (.normal x i o)) : At (K.post (.normal x i o)) j clear := by
  change j < 131*S.u-K.shrink x i o at hj
  have hi : j-7*K.shrink x i o < 131*S.u-8*K.shrink x i o := by omega
  change At (field short (131*S.u) (K.shrink x i o)) j clear
  rw [field]
  exact ((ground_at hi).right (short_shape.many (K.shrink x i o))).cast (by omega)

end Address

end Upstream.Parity
