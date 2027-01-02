import Upstream.M7N3.Pump

/-!
# Compiling the two lists of cuts

The two programs use exactly the same slots and units. Only the probe
within a control unit depends on the phase. The partition takes the
final sample at the end of the program, where both parities are zero.
-/

namespace Upstream.M7N3

open UTMs.Binary13 (Cell Rule slot_lt slot_le)

inductive Site (S : Layout)
  | field (q : Query S)
  | copy (j : ℕ) (h : j < S.middle)

namespace Site

variable {S : Layout} {A E : Type}

def idx : Site S → ℕ
  | .field q => (if q.back then S.front+S.middle else 0)+q.j
  | .copy j _ => S.front+j

def slot : Site S → ℕ
  | .field q => q.slot
  | .copy j _ => S.col (j/48)

def atIndex (S : Layout) (i : ℕ) : Site S :=
  if h : i < S.front then .field ⟨false,i,h⟩
  else if g : i-S.front < S.middle then .copy (i-S.front) g
  else if k : i-S.front-S.middle < S.back then .field ⟨true,i-S.front-S.middle,k⟩
  else .field ⟨false,0,by change 0 < 24*S.u; have := S.pos; omega⟩

theorem index {i : ℕ} (h : i < S.count) : (atIndex S i).idx = i := by
  rw [S.parts] at h
  unfold atIndex
  split_ifs <;> simp only [idx,Bool.false_eq_true,↓reduceIte] <;> omega

theorem range (s : Site S) : 1 ≤ s.slot ∧ s.slot + 1 ≤ S.slots := by
  cases s with
  | field q => exact q.range
  | copy j h =>
    have := S.col_bound h
    have := S.end_eq
    have := S.slots_eq
    unfold Layout.pump at *
    simp only [slot]; omega

variable (K : Address S A E) (f : Rule A E) (p : Bool)

def pos : Site S → ℕ
  | .field q => q.pos K
  | .copy j _ => S.sub (j/48)

def bit : Site S → ℕ
  | .field q => 32 + ask p (q.base K)
  | .copy j _ => K.offset f j

def within (s : Site S) := 64*s.pos K + s.bit K f p

def cut (s : Site S) := s.slot*S.size + s.within K f p

theorem band (s : Site S) : S.Zone (s.pos K) := by
  cases s with
  | field q => exact q.zone K
  | copy j h => exact .inr (S.sub_bound _)

theorem low (s : Site S) : s.bit K f p < 64 := by
  cases s with
  | field q =>
    have := ask_lt p (q.base K)
    simp only [bit]; omega
  | copy j h => exact K.offset_lt f _

theorem bound (s : Site S) : s.within K f p < S.size := by
  have := s.low K f p
  have := (s.band K).upper
  unfold within Layout.size
  omega

theorem starts (s : Site S) : 0 < s.cut K f p := by
  have := (s.band K).lower
  have := S.wide
  unfold cut within
  omega

theorem ends (s : Site S) : s.cut K f p < S.span := by
  have := s.range
  have := S.slots_eq
  exact slot_lt (j := 0) (by omega) (s.bound K f p)

theorem number (s : Site S) :
    s.cut K f p = 64*(s.slot*S.u+s.pos K)+s.bit K f p := by
  unfold cut within Layout.size; ring

theorem ordered (s t : Site S) (h : s.idx < t.idx) : s.cut K f p < t.cut K f p := by
  have earlier {a b : Site S} (e : a.slot < b.slot) : a.cut K f p < b.cut K f p :=
    slot_lt e (a.bound K f p)
  have := S.gap
  unfold Layout.pump at *
  cases s with
  | field q =>
    have := q.bound
    cases t with
    | field r =>
      have := r.bound
      apply earlier
      simp only [idx] at h
      simp only [slot,Query.slot]
      split_ifs at * <;> omega
    | copy j hj =>
      apply earlier
      have := S.col_bound hj
      unfold Layout.pump at *
      simp only [idx] at h
      simp only [slot,Query.slot]
      split_ifs at * <;> omega
  | copy i hi =>
    cases t with
    | field q =>
      apply earlier
      have := S.col_bound hi
      have := q.bound
      simp only [idx] at h
      simp only [slot,Query.slot]
      split_ifs at * <;> omega
    | copy j hj =>
      rw [number,number]
      simp only [idx] at h
      simp only [slot,pos,bit]
      have h' : i < j := by omega
      by_cases he : i/48 = j/48
      · rw [he]; exact Nat.add_lt_add_left (K.offset_order f h' he) _
      · have := S.col_order (show i/48 < j/48 by omega)
        have := K.offset_lt f i
        omega

def probes : Probes S.count S.span where
  cut i := (atIndex S i).cut K f p
  pos i _ := starts K f p _
  bound i _ := ends K f p _
  ordered i j h hj := ordered K f p _ _ (by rw [index (by omega),index hj]; exact h)

def program : Program where
  d := S.d
  part b := code (probes K f b).groups
  size b := by rw [code_size, ((probes K f b).sizes S.positive).1, S.span_eq]

end Site

end Upstream.M7N3
