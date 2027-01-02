import Upstream.Parity.Query

/-!
# Three uses of the same table

The shift of an ordinary packet selects one of the finite rule's entries.
A grower has shift zero. Its special marks become visible together only
in the last read of a train. The drain has shift 2048 and sees the same
mask in every slot. The three address ranges are disjoint.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity

variable [fmt : Mode]

namespace Query

variable {S : Layout}

/-- Recover the only possible query at a given slot. The two
fields occupy disjoint intervals of slot numbers. -/
def check (s i : ℕ) (g : Query S → Bool) : Bool :=
  if h : 3+i ≤ s ∧ s < 3+i+S.front then
    g ⟨false,s-(3+i),by simp; omega⟩
  else if h : S.last+i ≤ s ∧ s < S.last+i+S.back then
    g ⟨true,s-(S.last+i),by simp; omega⟩
  else false

theorem check_iff (s i : ℕ) (g : Query S → Bool) :
    check s i g = true ↔ ∃ q, s = q.slot+i ∧ g q = true := by
  constructor
  · unfold check
    split_ifs
    · exact fun h => ⟨_,by show s = 3+(s-(3+i))+i; omega,h⟩
    · exact fun h => ⟨_,by show s = S.last+(s-(S.last+i))+i; omega,h⟩
    · simp
  · rintro ⟨⟨b,j,hj⟩,rfl,hg⟩
    have := S.gap
    unfold Layout.pump at *
    have h := hj
    cases b <;> simp only [slot, Bool.false_eq_true,↓reduceIte] at *
    · unfold check
      rw [dite_eq_left (by omega)]
      simpa only [show 3+j+i-(3+i) = j by omega] using hg
    · unfold check
      rw [dite_eq_right (by omega),dite_eq_left (by omega)]
      simpa only [show S.last+j+i-(S.last+i) = j by omega] using hg

end Query

namespace Address

open UTMs.Binary13 (Cell Face Rule plain)

variable {S : Layout} {A E : Type} (K : Address S A E) (f : Rule A E)

def release (s t : ℕ) :=
  ∃ q : Query S, s = q.slot+1 ∧ t = q.pos K ∧ q.flip K = true

def table (p : Bool) (s t : ℕ) :=
  ∃ (q : Query S) (x : Face A) (e : Option E), s = q.slot ∧ t+K.delta x e = q.pos K ∧
    (q.base K ^^ q.out K (f x p e)) = true

def entry (p : Bool) (t : ℕ) (q : Query S) :=
  let v := K.read (q.pos K-t)
  decide (t+K.delta v.1 v.2 = q.pos K) && (q.base K ^^ q.out K (f v.1 p v.2))

@[irreducible] def flag (p : Bool) (s t : ℕ) :=
  (S.stamp (t+2048)).get p ||
  Query.check s 1 (fun q => decide (t = q.pos K) && q.flip K) ||
  Query.check s 0 (K.entry f p t)

def mark (s t : ℕ) : Mark := ⟨K.flag f false s t, K.flag f true s t⟩

variable {p : Bool} {s t : ℕ}

theorem bit : (K.mark f s t).get p = true ↔
    (S.stamp (t+2048)).get p = true ∨ K.release s t ∨ K.table f p s t := by
  have he : (K.mark f s t).get p = K.flag f p s t := by cases p <;> rfl
  rw [he,flag,Bool.or_eq_true,Bool.or_eq_true,or_assoc,Query.check_iff,Query.check_iff]
  simp only [release, Bool.and_eq_true,decide_eq_true_iff,Nat.add_zero]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨q,hs,h⟩
    simp only [entry,Bool.and_eq_true,decide_eq_true_iff] at h
    exact ⟨q,_,_,hs,h⟩
  · rintro ⟨q,x,e,hs,h,hb⟩
    refine ⟨q,hs,?_⟩
    have hi : q.pos K-t = K.base x+K.fine e := by unfold delta at h; omega
    simp only [entry,hi,K.recover,h,decide_true,Bool.true_and,hb]

theorem table_range (h : K.table f p s t) : t+2048 < S.w := by
  obtain ⟨q,x,e,_,he,_⟩ := h
  have := q.bounds K
  have := K.low x
  unfold delta at *
  omega

theorem release_range (h : K.release s t) : S.w ≤ t ∧ t ≤ S.w+1536 := by
  obtain ⟨q,_,rfl,_⟩ := h
  exact q.bounds K

theorem mask_range (h : (S.stamp (t+2048)).get p = true) : S.w ≤ t+2048 ∧ t < S.w := by
  have h' : (decide (S.w+1024 ≤ t+2048 ∧ t+2048 ≤ S.w+1536)) = true := by
    cases p <;> exact h
  have := of_decide_eq_true h'
  omega

theorem clean (s : ℕ) (h : 3*S.w ≤ t) : K.mark f s t = clear := by
  have hc (p : Bool) : (K.mark f s t).get p = false := by
    apply Bool.eq_false_iff.mpr
    intro ht'
    rcases (K.bit f).mp ht' with hm|hr|ht
    · have := mask_range hm; omega
    · have := K.release_range hr
      have := S.wide
      omega
    · have := K.table_range f ht
      omega
  exact congrArg₂ Upstream.M7N3.Mark.mk (hc false) (hc true)

theorem on_normal (q : Query S) (x : Face A) (p : Bool) (e : Option E) :
    (K.mark f q.slot (q.pos K-K.delta x e)).get p =
      (q.base K ^^ q.out K (f x p e)) := by
  have := q.bounds K
  have := S.wide
  have : 4096 ≤ K.delta x e := by unfold delta; have := K.low x; omega
  have : 4*K.delta x e ≤ S.w := K.high x e
  have he := Nat.sub_add_cancel (by omega : K.delta x e ≤ q.pos K)
  rw [Bool.eq_iff_iff, K.bit f]
  constructor
  · rintro (h|h|h)
    · have := mask_range h; omega
    · have := K.release_range h; omega
    · obtain ⟨q',y,g,hq,hg,hb⟩ := h
      obtain rfl := q.unique q' hq
      obtain ⟨rfl,rfl⟩ := K.unique x e y g (Nat.add_left_cancel (he.trans hg.symm))
      exact hb
  · exact fun h => .inr (.inr ⟨q,x,e,rfl,he,h⟩)

theorem on_drain (s : ℕ) (q : Query S) (p : Bool) :
    (K.mark f s (q.pos K-2048)).get p = q.down K := by
  have := q.bounds K
  have := S.wide
  rw [Bool.eq_iff_iff,K.bit f, Nat.sub_add_cancel (by omega : 2048 ≤ q.pos K),q.stamp K]
  have hg (b : Bool) : (both b).get p = b := by cases p <;> rfl
  rw [hg]
  refine ⟨?_,fun h => .inl h⟩
  rintro (h|h|h)
  · exact h
  · have := K.release_range h; omega
  · have := K.table_range f h; omega

theorem on_grow (s : ℕ) (q : Query S) (p : Bool) :
    (K.mark f s (q.pos K)).get p = (if s = q.slot+1 then q.flip K else false) := by
  have := q.bounds K
  rw [Bool.eq_iff_iff,K.bit f]
  constructor
  · rintro (h|h|h)
    · have := mask_range h; omega
    · obtain ⟨t,he,ht,hf⟩ := h
      obtain rfl := t.special K q hf ht.symm
      rwa [he,ite_eq_left rfl]
    · have := K.table_range f h; omega
  · split
    · exact fun h => .inr (.inl ⟨q,by assumption,rfl,h⟩)
    · intro h; contradiction

end Address
end Upstream.Parity
