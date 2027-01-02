import Upstream.Parity.Fields

/-!
# One control probe per slot

Each token of the two outer fields gets a distinct slot. Within that
slot we distinguish two further questions. Does the answer change for
a drain, and does it change for the spare packet at the end of a train?
Only the latter probes need distinct positions within a slot.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity

variable [fmt : Mode]

open UTMs.Binary13 (Cell Face Rule plain)

namespace Layout

variable (S : Layout)

def pump := 5+S.front
def last := S.r-134-S.back

theorem space : 3*S.pump+2*S.r < 3*S.last := by
  have := S.wide
  have hr := S.room
  unfold pump last front back u
  rcases rates with h | h | h <;> rw [h] at hr ⊢ <;> omega

theorem gap : S.pump < S.last := by have := S.space; omega

theorem end_eq : S.last+S.back+134 = S.r := by
  have := S.gap
  unfold last at *
  omega

end Layout

structure Query (S : Layout) where
  back : Bool
  j : ℕ
  bound : j < if back then S.back else S.front

namespace Query

variable {S : Layout} {A E : Type}

def slot (q : Query S) := (if q.back then S.last else 3)+q.j

theorem range (q : Query S) : 1 ≤ q.slot ∧ q.slot + 1 ≤ S.slots := by
  have := S.end_eq
  have := S.gap
  have hb := q.bound
  unfold Layout.pump at *
  unfold slot Layout.slots
  split_ifs at * <;> omega

theorem unique (q t : Query S) (h : q.slot = t.slot) : q = t := by
  rcases q with ⟨i,j,hj⟩
  rcases t with ⟨a,b,hb⟩
  have := S.gap
  unfold Layout.pump at *
  have h₁ := hj
  have h₂ := hb
  cases i <;> cases a <;> simp only [slot, Bool.false_eq_true,↓reduceIte] at *
  all_goals congr <;> omega

variable (K : Address S A E)

def out (q : Query S) (x : Cell A E) := K.answerAt q.back q.j x
def base (q : Query S) := q.out K (plain .blank)
def flip (q : Query S) := q.base K ^^ q.out K (plain .pad)
def down (q : Query S) := q.base K ^^ q.out K .drain

def tag (q : Query S) :=
  if q.flip K then (if q.back then batch+1 else 1) + q.j%batch else 0

def pos (q : Query S) := S.w + q.tag K + (if q.down K then 1024 else 0)

theorem tag_bound (q : Query S) : q.tag K ≤ 768 := by
  unfold tag
  rcases batches with h | h | h <;> rw [h] <;> split_ifs <;> omega

theorem bounds (q : Query S) : S.w ≤ q.pos K ∧ q.pos K ≤ S.w+1792 := by
  have := q.tag_bound K
  unfold pos
  split <;> omega

theorem zone (q : Query S) : S.Zone (q.pos K) := by
  have := q.bounds K
  have := S.wide
  exact .inl ⟨by omega,by omega⟩

set_option maxRecDepth 16384 in
theorem stamp (q : Query S) : S.stamp (q.pos K) = both (q.down K) := by
  have := q.tag_bound K
  have := S.wide
  rw [Layout.stamp,pos]
  cases h : q.down K <;> congr 1
  · apply decide_eq_false; simp only [Bool.false_eq_true,↓reduceIte]; omega
  · apply decide_eq_true; simp only [↓reduceIte]; omega

set_option maxRecDepth 16384 in
theorem interval (q : Query S) (h : q.flip K = true) :
    let a := if q.back then S.u+4096 else 4096
    batch*a ≤ q.j ∧ q.j < batch*a+batch := by
  have hn : q.base K ≠ q.out K (plain .pad) := by
    intro he
    rw [flip,he,Bool.xor_self] at h
    contradiction
  have := S.wide
  have hu : S.u = 64*S.w := rfl
  simp only [base,out,Address.answerAt,plain] at hn
  cases hs : q.back
  · simp only [hs,Bool.false_eq_true,↓reduceIte,Address.pre,K.blank,K.pad] at hn
    exact change (a := 4096) long_shape (by omega) hn
  · simp only [hs,↓reduceIte,Address.post,Address.shrink,K.blank,K.pad,K.zero,
      Nat.add_zero,Nat.sub_zero] at hn
    exact change (a := S.u+4096) short_shape (by omega) hn

theorem special (q t : Query S) (h : q.flip K = true) (e : q.pos K = t.pos K) : q = t := by
  have := q.tag_bound K
  have := t.tag_bound K
  have he : q.tag K = t.tag K := by
    unfold pos at e
    split_ifs at * <;> omega
  rw [tag,tag,h,ite_eq_left rfl] at he
  cases hf : t.flip K
  · rw [hf,ite_eq_right (by decide : false ≠ true)] at he
    split_ifs at he <;> omega
  · rw [hf,ite_eq_left rfl] at he
    have := q.interval K h
    have := t.interval K hf
    apply unique
    unfold slot
    rcases batches with hb | hb | hb <;> simp only [hb] at * <;> split_ifs at * <;> omega

end Query

end Upstream.Parity
