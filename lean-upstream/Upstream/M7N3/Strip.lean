import Upstream.M7N3.Tile

/-!
# Strips of marked units

Both the tape length and the token count are measured in units. An
ordinary unit contributes one to both measures. A short or long piece
changes the tape length by one while still using eight units of tokens.
-/

namespace Upstream.M7N3

open List Utmost.M7N3
open UTMs.Binary13 (copies copies_length copies_succ copies_succ' copies_add)

variable {x y : Word} {n m k l i : ℕ} {z : Mark}

structure Shape (x : Word) (n m : ℕ) : Prop where
  size : (raw x).length = 64*n
  count : x.length = 24*m
  even : parity x = false

namespace Shape

theorem append (h : Shape x n m) (g : Shape y k l) : Shape (x ++ y) (n+k) (m+l) := by
  refine ⟨?_,?_,?_⟩
  · rw [raw_append,length_append,h.size,g.size,Nat.mul_add]
  · rw [length_append,h.count,g.count,Nat.mul_add]
  · rw [parity_append,h.even,g.even]; rfl

theorem cast (h : Shape x n m) (h₁ : n = k) (h₂ : m = l) : Shape x k l := h₁ ▸ h₂ ▸ h

theorem many (h : Shape x n m) (j : ℕ) : Shape (copies j x) (j*n) (j*m) := by
  induction j with
  | zero => rw [Nat.zero_mul,Nat.zero_mul]; exact ⟨rfl,rfl,rfl⟩
  | succ j ih => rw [copies_succ',Nat.succ_mul,Nat.succ_mul]; exact ih.append h

theorem skip (h : Shape x n m) (y : Word) (i : ℕ) :
    phase (x ++ y) (24*m + i) = phase y i := by
  rw [← h.count,phase_right,h.even,Bool.false_xor]

end Shape

set_option maxRecDepth 4096 in
theorem unit_shape (z : Mark) : Shape (unit z) 1 1 := by
  rcases z with ⟨_ | _, _ | _⟩ <;> exact ⟨rfl,rfl,rfl⟩

def short := copies 16 (replicate 8 true ++ replicate 4 false)
def long := copies 16 (replicate 12 false)

private theorem piece {b : ℕ} (h : (raw x).length = 4*b)
    (ht : x.length = 12) (hp : parity x = false) : Shape (copies 16 x) b 8 := by
  have aux (j : ℕ) : (raw (copies j x)).length = 4*b*j ∧ parity (copies j x) = false := by
    induction j with
    | zero => rw [Nat.mul_zero]; exact ⟨rfl,rfl⟩
    | succ j ih =>
      rw [copies_succ',raw_append,length_append,parity_append,ih.1,h,ih.2,hp,Nat.mul_succ]
      exact ⟨rfl,rfl⟩
  exact ⟨by rw [(aux 16).1]; ring, by rw [copies_length,ht], (aux 16).2⟩

theorem short_shape : Shape short 7 8 := piece rfl rfl rfl
theorem long_shape : Shape long 9 8 := piece rfl rfl rfl

/-- A unit at position i with an even prefix. -/
def At (x : Word) (i : ℕ) (z : Mark) :=
  ∃ a b, raw x = a ++ raw (unit z) ++ b ∧ a.length = 64*i ∧ parity a = false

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
  · rw [parity_append,parity_raw,g.even,h]; rfl

theorem cast (h : At x i z) (e : i = k) : At x k z := e ▸ h

theorem read (h : At x i z) (hk : k ≤ 64) :
    phase (raw x) (64*i+k) = phase (raw (unit z)) k := by
  obtain ⟨a,b,e,f,h⟩ := h
  rw [e,append_assoc,← f,phase_right,h,Bool.false_xor,phase_left]
  exact hk.trans (unit_shape _).size.ge

theorem end_even (h : At x i z) : phase (raw x) (64*(i+1)) = false := by
  rw [Nat.mul_succ,h.read le_rfl]
  rw [phase,take_of_length_le (unit_shape z).size.le,parity_raw,(unit_shape z).even]

end At

def strip : ℕ → (ℕ → Mark) → Word
  | 0, _ => []
  | n+1, f => strip n f ++ unit (f n)

theorem strip_shape (n : ℕ) (f : ℕ → Mark) : Shape (strip n f) n n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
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

theorem strip_phase (f : ℕ → Mark) (h : i < n) (hk : k ≤ 24) :
    phase (strip n f) (24*i+k) = phase (unit (f i)) k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [strip]
    by_cases hi : i < n
    · rw [phase_left _ _ (by rw [(strip_shape _ _).count]; omega),ih hi]
    · have he : i = n := by omega
      subst i
      exact (strip_shape n f).skip _ _

def ground (n : ℕ) := strip n (fun _ => clear)
theorem ground_shape (n : ℕ) : Shape (ground n) n n := strip_shape _ _
theorem ground_at (h : i < n) : At (ground n) i clear := strip_at _ h

end Upstream.M7N3
