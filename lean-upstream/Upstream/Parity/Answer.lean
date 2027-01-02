import Upstream.Parity.Sites

/-!
# Reading a packet

An answer specifies which unit a site reads. For a control token the
unit must carry the requested correction to the blank answer. The
middle of a packet always comes from clean units.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity.Site

variable [fmt : Mode]

open List Utmost.M7N3
open UTMs.Binary13 (Cell Face Rule plain slot_le)

variable {S : Layout} {A E : Type} (K : Address S A E) (f : Rule A E) (p : Bool)

def Answer (x y : Cell A E) (i : ℕ) : Site S → Prop
  | .field q => ∃ z, At (K.packet f x) i z ∧ z.get p = (q.base K ^^ q.out K y)
  | .copy _ _ => At (K.packet f x) i clear

theorem hit (x y : Cell A E) (s : Site S) {i : ℕ} (h : Answer K f p x y i s) :
    read (raw (K.packet f x)) (width*i + s.bit K f p) = some (signature (K.packet f y) (s.idx+1)) := by
  cases s with
  | field q =>
    obtain ⟨z,hz,hg⟩ := h
    rw [hz.read (low K f p _) (valid K f p _),bit,answer,hg,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
    have := q.bound
    rw [idx,Query.out,Option.some.injEq]
    cases he : q.back
    · simp only [he,Bool.false_eq_true,↓reduceIte] at this
      simp only [Bool.false_eq_true,↓reduceIte,zero_add]
      exact (K.pre_phase f y this).symm
    · exact (K.post_phase f y q.j).symm
  | copy j hj =>
    change At (K.packet f x) i clear at h
    rw [h.read (low K f p _) (valid K f p _),bit,K.offset_correct f hj,idx,K.middle_phase f y hj]

theorem normal_answer (x : Face A) (e i o : Option E) (s : Site S) :
    Answer K f p (.normal x i o) (f x p e) (s.slot*S.u+s.pos K-K.fine e) s := by
  have g := K.ordinary f x e i o s.range.1 (by have := s.range; omega : s.slot ≤ S.slots)
    (s.band K).lower (s.band K).upper
  cases s with
  | field q => exact ⟨_, g, K.on_normal f q x p e⟩
  | copy j hj =>
    have : 4*K.delta x e ≤ S.w := K.high x e
    have := S.sub_bound (j/(2*rate))
    rw [K.clean f _ (by simp only [pos]; omega)] at g
    exact g

theorem normal_bit (x : Face A) (e i o : Option E) (s : Site S) (u : Word)
    (hl : u.length = width*K.fine e) (hz : parity u = false) :
    read (u ++ raw (K.packet f (.normal x i o))) (s.cut K f p) =
      some (signature (K.packet f (f x p e)) (s.idx+1)) := by
  have h := hit K f p _ _ s (normal_answer K f p x e i o s)
  have := (s.band K).lower
  have := K.fine_bound e
  have := S.wide
  have hi : 0 < width*(s.slot*S.u+s.pos K-K.fine e) + s.bit K f p := by
    rcases widths with h | h <;> rw [h] <;> omega
  rw [number, show width*(s.slot*S.u+s.pos K) + s.bit K f p =
    u.length + (width*(s.slot*S.u+s.pos K-K.fine e) + s.bit K f p) by rw [hl,← Nat.add_assoc,← Nat.mul_add]; congr 2; omega,
    read_right _ _ (pos_allowed hi) hz]
  exact h

theorem normal (x : Face A) (e i o e' : Option E)
    (h : K.fine e + K.fine o = K.fine i + K.fine e') :
    (program K f).Flow p (width*K.fine e) (raw (K.packet f (.normal x i o)))
      (!p) (width*K.fine e') (raw (K.packet f (f x p e))) := by
  intro u hl hz
  let w := raw (K.packet f (.normal x i o))
  let j := w.length-width*K.fine e'
  have hb : width*K.fine e + w.length = S.span + width*K.fine e' :=
    K.normal_length f x e i o e' h
  have hs : width*K.fine e ≤ S.span := by
    have := K.fine_bound e
    have := S.large
    have ht := slot_le (U := S.size) (show 1 ≤ S.r by omega)
    rw [one_mul] at ht
    unfold Layout.span Layout.size Layout.u at *
    exact le_trans (Nat.mul_le_mul_left width (by omega)) ht
  have hj : j ≤ w.length := Nat.sub_le ..
  have he : u ++ w = u ++ w.take j ++ w.drop j := by rw [append_assoc,take_append_drop]
  have hw : parity w = false := K.even f _
  have ht : parity (w.take j) = false := K.boundary f x i o e'
  have hv : parity (w.drop j) = false := by
    rw [← take_append_drop j w,parity_append,ht,Bool.false_xor] at hw
    exact hw
  have ha : (u ++ w.take j).length = S.span := by
    rw [length_append, length_take_of_le hj]
    unfold j; omega
  have hp : parity (u ++ w.take j) = false := by rw [parity_append,hz,ht]; rfl
  refine ⟨_,_,he,by rw [length_drop]; unfold j; omega,hv,Program.one ?_ hp (K.even f _)⟩
  apply sample (probes K f p) S.positive ha (K.length f _) (hp.trans (K.shape f _).even.symm)
  intro k hk
  have g := normal_bit K f p x e i o (atIndex S k) u hl hz
  rw [index (by omega)] at g
  change read (u ++ w) ((probes K f p).cut k) = _ at g
  rw [he,read_left _ _ (by rw [ha]; exact (probes K f p).bound _ hk)] at g
  exact g

end Upstream.Parity.Site
