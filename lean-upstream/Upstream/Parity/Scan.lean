import Upstream.Parity.Control

/-!
# Scanning the records

An endpoint occurs twice per record. The two copies surround r blanks
and any number of accumulated spares. A signal always grows precisely
the r blanks. The right copy removes its own signal from the parity it
observes, so the two copies agree on the updated letter.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity.Board

variable [fmt : Mode]

open List UTMs
open UTMs.Binary13 (Cell Face Rule plain Plan Job)
open UTMs.Binary13.Plan (Role Pulse Storage values)
open UTMs.Binary14.Parity (scan)

variable {σ α : Type} {P : Plan σ α} (D : Kit P)

def buffer (bs : List Bool) : Line σ α := bs.map (fun b => plain (temp b))

def train (r : ℕ) : Line σ α := replicate r (plain .blank)
def spares (k : ℕ) : Line σ α := replicate k (plain .pad)

def record (r : ℕ) (s : σ) (x : α) (k : ℕ) : Line σ α :=
  [put s (.left x)] ++ train r ++ spares k ++ [put s (.right x)]

def rack (r : ℕ) (s : σ) (xs : Storage α) : Line σ α :=
  xs.flatMap fun x => record r s x.1 x.2

def row (r : ℕ) (s : σ) (bs : List Bool) (xs : Storage α) : Line σ α :=
  [put s .gate] ++ train r ++ buffer bs ++ [put s .endcap] ++ rack r s xs ++ [put s .tail]

omit fmt in
theorem row_ne (r : ℕ) (s : σ) (bs : List Bool) (xs : Storage α) : row r s bs xs ≠ [] :=
  by simp [row]

def signal (b : Bool) : Wires (Pulse σ α) := (pulse b,none)

def enter (P : Plan σ α) (s : σ) : Role α → Wires (Pulse σ α)
  | .right x => signal (P.signal s x)
  | _ => idle

def exit (P : Plan σ α) (s : σ) : Role α → Wires (Pulse σ α)
  | .left x => signal (P.signal s x)
  | _ => idle

theorem point {s : σ} (ho : P.order s = .scan) (l : Role α) (i t : Bool) :
    Four D t i i (enter P s l) (exit P s l) [put s l]
      [put (P.next s t) (revised P s (P.prior s l i) t l)] := by
  apply Four.control
  intro p u
  refine ⟨face (.arm s p) l,face (.sense s p u) l,face (.edit s (P.prior s l i) (p ^^ i) u) l,
    ?_,?_,?_,?_⟩
  · simp only [face,rule,control,ho]
    cases l <;> rfl
  · change plain (face (.sense s p (p ^^ (p ^^ u))) l) = _
    rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  · change plain (face (.edit s (P.prior s l (p ^^ (p ^^ i))) (p ^^ i) u) l) =
      .normal _ (enter P s l).2 (exit P s l).2
    rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
    cases l <;> rfl
  · let z := p ^^ i
    have e : (z ^^ (z ^^ u ^^ t) ^^ u) = t := by cases z <;> cases u <;> cases t <;> rfl
    change put (P.next s (z ^^ (z ^^ u ^^ t) ^^ u)) (revised P s _ (z ^^ (z ^^ u ^^ t) ^^ u) l) = _
    rw [e]

theorem scan_inside (b i t : Bool) (k : ℕ) :
    Four D t i (i ^^ b) (signal b) (signal b) (train D.r ++ spares k)
      (train D.r ++ spares (b.toNat+k)) := by
  have hp : Four D t (i ^^ b) (i ^^ b) (signal b) (signal b) (spares k) (spares k) := by
    apply Four.many _ k
    exact Four.same .pad (fun _ => rfl) (by cases b <;> intro p <;> rfl) (fun _ => rfl)
  cases b with
  | false =>
    rw [Bool.xor_false] at hp
    rw [Bool.toNat_false,zero_add,Bool.xor_false]
    exact ((Four.same .blank (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)).many D.r).append hp
  | true =>
    rw [Bool.xor_true] at hp
    rw [Bool.toNat_true,Bool.xor_true,spares,spares,replicate_add 1,← append_assoc]
    exact (Four.boost _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)).append hp

theorem scan_record {s : σ} (ho : P.order s = .scan) (x : α) (i t : Bool) (k : ℕ) :
    Four D t i (i ^^ P.signal s x) idle idle (record D.r s x k)
      (record D.r (P.next s t) (P.edit s x i t) ((P.signal s x).toNat+k)) := by
  have h := point D ho (.right x) (i ^^ P.signal s x) t
  simp only [Plan.prior,Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at h
  rw [record,record,append_assoc [_],append_assoc [put (P.next s t) _]]
  exact ((point D ho (.left x) i t).append
    (scan_inside D (P.signal s x) i t k)).append h

theorem scan_rack {s : σ} (ho : P.order s = .scan) (xs : Storage α) (i t : Bool) :
    let v := scan (P.signal s) i (values xs)
    ∃ ys, values ys = v.2.map (P.result s t) ∧
      Four D t i v.1 idle idle (rack D.r s xs) (rack D.r (P.next s t) ys) := by
  induction xs generalizing i with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons x xs ih =>
    obtain ⟨ys,hy,h⟩ := ih (i ^^ P.signal s x.1)
    refine ⟨(P.edit s x.1 i t,(P.signal s x.1).toNat+x.2)::ys,?_,
      (scan_record D ho x.1 i t x.2).append h⟩
    simp only [values,map_cons,scan,Plan.result] at hy ⊢
    rw [hy]

end Upstream.Parity.Board
