import Upstream.Parity.Program

/-!
# Strips of marked units

Both the tape length and the token count are measured in units. An
ordinary unit contributes one to both measures. A short or long piece
changes the tape length by one while still using eight units of tokens.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity

variable [fmt : Mode]

open List Utmost.M7N3
open UTMs.Binary13 (copies copies_length copies_succ copies_succ' copies_add)

variable {x y : Word} {n m k l i : ℕ} {z : Mark}

structure Shape (x : Word) (n m : ℕ) : Prop where
  size : (raw x).length = width*n
  count : x.length = rate*m
  even : parity (raw x) = false

namespace Shape

theorem append (h : Shape x n m) (g : Shape y k l) : Shape (x ++ y) (n+k) (m+l) := by
  refine ⟨?_,?_,?_⟩
  · rw [raw_append,length_append,h.size,g.size,Nat.mul_add]
  · rw [length_append,h.count,g.count,Nat.mul_add]
  · rw [raw_append,parity_append,h.even,g.even]; rfl

theorem cast (h : Shape x n m) (h₁ : n = k) (h₂ : m = l) : Shape x k l := h₁ ▸ h₂ ▸ h

theorem many (h : Shape x n m) (j : ℕ) : Shape (copies j x) (j*n) (j*m) := by
  induction j with
  | zero => rw [Nat.zero_mul,Nat.zero_mul]; constructor <;> rcases fmt with _ | (_ | _) <;> rfl
  | succ j ih => rw [copies_succ',Nat.succ_mul,Nat.succ_mul]; exact ih.append h

theorem skip (h : Shape x n m) (y : Word) {i : ℕ} (hi : 0 < i) :
    signature (x ++ y) (rate*m + i) = signature y i := by
  rw [← h.count,signature_right x y hi h.even]

end Shape

set_option maxRecDepth 4096 in
theorem unit_shape (z : Mark) : Shape (unit z) 1 1 := by
  constructor <;> rcases fmt with _ | (_ | _) <;> rcases z with ⟨_ | _, _ | _⟩ <;> rfl

def short := copies 16 (match fmt with
  | .short => replicate 8 true ++ replicate 4 false
  | .guarded .twelve => replicate 16 true
  | .guarded .eleven => copies 2 (replicate 8 true ++ replicate 4 false))
def long := copies 16 (match fmt with
  | .short => replicate 12 false
  | .guarded .twelve => replicate 16 false
  | .guarded .eleven => replicate 24 false)

private theorem piece {b : ℕ} (h : 16*(raw x).length = width*b)
    (ht : 16*x.length = rate*8) (hp : parity (raw x) = false) : Shape (copies 16 x) b 8 := by
  have aux (j : ℕ) : (raw (copies j x)).length = j*(raw x).length ∧
      parity (raw (copies j x)) = false := by
    induction j with
    | zero => rw [Nat.zero_mul]; rcases fmt with _ | (_ | _) <;> exact ⟨rfl,rfl⟩
    | succ j ih =>
      rw [copies_succ',raw_append,length_append,parity_append,ih.1,ih.2,hp,Nat.succ_mul]
      exact ⟨rfl,rfl⟩
  exact ⟨(aux 16).1.trans h,by rw [copies_length];exact ht,(aux 16).2⟩

set_option maxRecDepth 4096 in
theorem short_shape : Shape short 7 8 := by
  unfold short; apply piece <;> rcases fmt with _ | (_ | _) <;> rfl
set_option maxRecDepth 4096 in
theorem long_shape : Shape long 9 8 := by
  unfold long; apply piece <;> rcases fmt with _ | (_ | _) <;> rfl

/-- A unit at position i with an even prefix. -/
def At (x : Word) (i : ℕ) (z : Mark) :=
  ∃ a b, raw x = a ++ raw (unit z) ++ b ∧ a.length = width*i ∧ parity a = false

namespace At

theorem last (z : Mark) : At (unit z) 0 z :=
  ⟨[],[],by simp,rfl,rfl⟩

theorem left (h : At x i z) (y : Word) : At (x ++ y) i z := by
  obtain ⟨a,b,e,f,g⟩ := h
  exact ⟨a,b ++ raw y,by rw [raw_append,e,append_assoc],f,g⟩

theorem right (h : At y i z) (g : Shape x n m) : At (x ++ y) (n+i) z := by
  obtain ⟨a,b,e,f,h⟩ := h
  refine ⟨raw x ++ a,b,by simp only [raw_append,e,append_assoc],?_,?_⟩
  · rw [length_append,g.size,f,Nat.mul_add]
  · rw [parity_append,g.even,h]; rfl

theorem cast (h : At x i z) (e : i = k) : At x k z := e ▸ h

theorem read (h : At x i z) (hk : k < width) (ha : allowed k) :
    Parity.read (raw x) (width*i+k) = Parity.read (raw (unit z)) k := by
  obtain ⟨a,b,e,f,h⟩ := h
  rw [e,append_assoc,← f,read_right _ _ ha h,read_left]
  rw [(unit_shape _).size,mul_one]
  exact hk

theorem end_even (h : At x i z) : phase (raw x) (width*(i+1)) = false := by
  obtain ⟨a,b,e,f,h⟩ := h
  rw [Nat.mul_succ,e,append_assoc,← f,phase_right,h,Bool.false_xor,phase_left]
  · rw [phase,take_of_length_le (show (raw (unit z)).length ≤ width by rw [(unit_shape z).size,mul_one]),(unit_shape z).even]
  · rw [(unit_shape _).size,mul_one]

end At

def strip : ℕ → (ℕ → Mark) → Word
  | 0, _ => []
  | n+1, f => strip n f ++ unit (f n)

theorem strip_shape (n : ℕ) (f : ℕ → Mark) : Shape (strip n f) n n := by
  induction n with
  | zero => constructor <;> rcases fmt with _ | (_ | _) <;> rfl
  | succ n ih => exact ih.append (unit_shape _)

theorem strip_at (f : ℕ → Mark) (h : i < n) : At (strip n f) i (f i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [strip]
    by_cases hi : i < n
    · exact (ih hi).left _
    · have he : i = n := by omega
      subst i
      exact (At.last _).right (strip_shape n _)

theorem strip_phase (f : ℕ → Mark) (h : i < n) (hk : k ≤ rate) (hp : 0 < k) :
    signature (strip n f) (rate*i+k) = signature (unit (f i)) k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [strip]
    by_cases hi : i < n
    · have hle : rate*i+k ≤ (strip n f).length := by
        rw [(strip_shape _ _).count]
        apply (Nat.add_le_add_left hk _).trans
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ hi
      rw [signature_left _ _ hle,ih hi]
    · have he : i = n := by omega
      subst i
      exact (strip_shape n f).skip _ hp

def ground (n : ℕ) := strip n (fun _ => clear)
theorem ground_shape (n : ℕ) : Shape (ground n) n n := strip_shape _ _
theorem ground_at (h : i < n) : At (ground n) i clear := strip_at _ h

end Upstream.Parity
