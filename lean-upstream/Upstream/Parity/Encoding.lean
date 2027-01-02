import Upstream.M11N2.Tile
import Upstream.M12N2.Tile

/-!
# Shared interface for the parity queues

The packet compiler works with either observation rule. The shorter
tokens demand prescribed prefix parities. The binary tokens also
demand a tape one on each side of every cut. Their read operation
returns none when that condition fails.

There are no global instances. The compiler entry points select
their format locally.
-/

-- A choice local to a compiler, so a global instance would be ambiguous.
set_option linter.concreteInstances false

namespace Upstream.Parity

open List UTMs Utmost
open Utmost.M7N3 (Queue parity parity_append)
export Upstream.M7N3 (Word phase phase_left phase_right Mark clear both Probes)

@[class] inductive Mode where
  | short
  | guarded (s : Utmost.Paired.Style)

variable [fmt : Mode]

/-- Number of bits in a half-unit, and tokens in a complete unit. -/
def half := match fmt with | .short => 32 | .guarded _ => 128
def rate := match fmt with | .short => 24 | .guarded .twelve => 32 | .guarded .eleven => 48
def width := 2*half
def batch := 8*rate
def tick := match fmt with | .short => Utmost.M7N3.next | .guarded v => @Utmost.Paired.next v
def raw := match fmt with | .short => Upstream.M7N3.raw | .guarded v => @Upstream.Paired.raw v
def unit := match fmt with
  | .short => Upstream.M7N3.unit
  | .guarded .eleven => Upstream.M11N2.unit
  | .guarded .twelve => Upstream.M12N2.unit
def ask := match fmt with
  | .short => Upstream.M7N3.ask
  | .guarded .eleven => Upstream.M11N2.ask
  | .guarded .twelve => Upstream.M12N2.ask
def tap := match fmt with
  | .short => Upstream.M7N3.tap
  | .guarded .eleven => Upstream.M11N2.tap
  | .guarded .twelve => Upstream.M12N2.tap
def signature := match fmt with
  | .short => phase
  | .guarded _ => Upstream.Paired.signature
def read := match fmt with
  | .short => fun x i => some (phase x i)
  | .guarded _ => Upstream.Paired.read

def allowed (i : ℕ) := match fmt with
  | .short => True
  | .guarded _ => 0 < i

theorem parameters :
    (half = 32 ∧ rate = 24 ∧ width = 64 ∧ batch = 192) ∨
    (half = 128 ∧ rate = 48 ∧ width = 256 ∧ batch = 384) ∨
    (half = 128 ∧ rate = 32 ∧ width = 256 ∧ batch = 256) := by
  rcases fmt with _ | (_ | _)
  · exact .inl ⟨rfl,rfl,rfl,rfl⟩
  · exact .inr (.inl ⟨rfl,rfl,rfl,rfl⟩)
  · exact .inr (.inr ⟨rfl,rfl,rfl,rfl⟩)

theorem widths : width = 64 ∨ width = 256 := by have := parameters; omega
theorem rates : rate = 24 ∨ rate = 32 ∨ rate = 48 := by have := parameters; omega
theorem batches : batch = 192 ∨ batch = 256 ∨ batch = 384 := by have := parameters; omega

theorem rate_pos : 0 < rate := by have := parameters; omega
theorem width_pos : 0 < width := by have := parameters; omega
theorem pos_allowed {i : ℕ} (h : 0 < i) : allowed i := by
  cases fmt
  · trivial
  · exact h

theorem ask_lt (p t : Bool) : ask p t < half := by
  rcases fmt with _ | (_ | _)
  · exact Upstream.M7N3.ask_lt _ _
  · exact Upstream.M11N2.ask_lt _ _
  · exact Upstream.M12N2.ask_lt _ _

theorem tap_lt (z : Mark) {i : ℕ} (h : i < rate) : tap z i < half := by
  rcases fmt with _ | (_ | _)
  · exact Upstream.M7N3.tap_lt z h
  · exact (Upstream.M11N2.tap_bounds z h).2
  · exact (Upstream.M12N2.tap_bounds z h).2

theorem tap_allowed (z : Mark) {i k : ℕ} (h : i < rate) : allowed (k + tap z i) := by
  rcases fmt with _ | (_ | _)
  · trivial
  · exact Nat.add_pos_right _ (Upstream.M11N2.tap_bounds z h).1
  · exact Nat.add_pos_right _ (Upstream.M12N2.tap_bounds z h).1

theorem tap_mono (z : Mark) {i j : ℕ} (h : i < j) (hj : j < rate) :
    tap z i < tap z j := by
  rcases fmt with _ | (_ | _)
  · exact Upstream.M7N3.tap_mono z h hj
  · exact Upstream.M11N2.tap_mono z h hj
  · exact Upstream.M12N2.tap_mono z h hj

theorem answer (z : Mark) (p t : Bool) :
    read (raw (unit z)) (half + ask p t) = some (t ^^ z.get p) := by
  rcases fmt with _ | (_ | _)
  · exact congrArg some (Upstream.M7N3.answer z p t)
  · exact Upstream.M11N2.answer z p t
  · exact Upstream.M12N2.answer z p t

theorem print_unit (z : Mark) {i : ℕ} (hi : i < rate) (k : ℕ) (hk : k < 2) :
    read (raw (unit clear)) (half*k + tap z i) = some (signature (unit z) (i+1)) := by
  rcases fmt with _ | (_ | _)
  · exact congrArg some (Upstream.M7N3.print_unit z hi k hk)
  · exact Upstream.M11N2.print_unit z hi k hk
  · exact Upstream.M12N2.print_unit z hi k hk

theorem raw_append (x y : Word) : raw (x ++ y) = raw x ++ raw y := by
  cases fmt
  · exact Upstream.M7N3.raw_append _ _
  · exact @Upstream.Paired.raw_append _ _ _

theorem read_left (x y : Word) {i : ℕ} (h : i < x.length) :
    read (x ++ y) i = read x i := by
  cases fmt
  · exact congrArg some (phase_left x y h.le)
  · exact Upstream.Paired.read_left x y h

theorem read_right (x y : Word) {i : ℕ} (hi : allowed i) (h : parity x = false) :
    read (x ++ y) (x.length+i) = read y i := by
  cases fmt with
  | short =>
    simp only [read,phase_right,h,Bool.false_xor]
  | guarded v =>
    simp only [read,Upstream.Paired.read_right x y hi,h,Bool.false_xor]
    cases Upstream.Paired.read y i <;> rfl

theorem signature_left (x y : Word) {i : ℕ} (h : i ≤ x.length) :
    signature (x ++ y) i = signature x i := by
  cases fmt
  · exact phase_left x y h
  · cases i with
    | zero => rfl
    | succ i =>
      simp only [signature,Upstream.Paired.signature,getElem?_append_left (by omega : i < x.length)]

theorem signature_right (x y : Word) {i : ℕ} (hi : 0 < i)
    (h : parity (raw x) = false) :
    signature (x ++ y) (x.length+i) = signature y i := by
  cases fmt with
  | short =>
    change parity (Upstream.M7N3.raw x) = false at h
    rw [Upstream.M7N3.parity_raw] at h
    simp only [signature,phase_right,h,Bool.false_xor]
  | guarded v =>
    let _ := v
    change parity (Upstream.Paired.raw x) = false at h
    rw [Upstream.Paired.parity_raw,beq_eq_false_iff_ne] at h
    cases i with
    | zero => omega
    | succ i =>
      change Upstream.Paired.signature (x ++ y) (x.length+i+1) =
        Upstream.Paired.signature y (i+1)
      rw [Upstream.Paired.signature,Upstream.Paired.signature,
        getElem?_append_right (by omega : x.length ≤ x.length+i),Nat.add_sub_cancel_left,
        show (x.length+i)%2 = i%2 by omega]

/-- Short tokens put the final cut at the end of the word. Binary
tokens use all the interior cuts and then delete the remaining bits. -/
def program {m L : ℕ} (p : Probes m L) :=
  match fmt with
  | .short => Upstream.M7N3.code p.groups
  | .guarded _ => Upstream.Paired.code p

theorem program_size {m L : ℕ} (p : Probes m L) (hm : 0 < m) :
    (program p).length = L := by
  cases fmt
  · exact (Upstream.M7N3.code_size _).trans (p.sizes hm).1
  · exact Upstream.Paired.code_size p

theorem empty_halts {m L : ℕ} (p : Probes m L) (hm : 0 < m) (h : 1 < p.cut 0)
    (ds : Word) : Opt.Halts tick (program p ++ ds, []) := by
  cases fmt with
  | short =>
    cases @program .short _ _ p ++ ds <;> exact Opt.halts_now rfl
  | guarded v =>
    obtain ⟨cs,he⟩ := Upstream.Paired.code_head p hm h
    simp only [program,he]
    exact Opt.halts_now rfl

def Trace := match fmt with
  | .short => Upstream.M7N3.Trace
  | .guarded v => @Upstream.Paired.Trace v

theorem sample {m L : ℕ} (p : Probes m L) (hm : 0 < m) {x ts : Word}
    (hx : x.length = L) (ht : ts.length = m) (hz : parity x = parity (raw ts))
    (h : ∀ i, i < m → read x (p.cut i) = some (signature ts (i+1))) :
    Trace false (program p) x (raw ts) := by
  cases fmt with
  | short =>
    change parity x = parity (Upstream.M7N3.raw ts) at hz
    rw [Upstream.M7N3.parity_raw] at hz
    exact Upstream.M7N3.sample p hm hx ht hz fun i hi => Option.some.inj (h i (by omega))
  | guarded v => exact @Upstream.Paired.sample v _ _ p _ _ hx ht hz h

namespace Trace

variable {a : Bool} {cs x y w v : Word}

theorem size (h : Trace a cs x y) : cs.length = x.length := by
  cases fmt
  · exact Upstream.M7N3.Trace.size h
  · exact Upstream.Paired.Trace.size h

theorem run (h : Trace a cs x y) (ds : Word) (hw : parity w = a)
    (he : w ++ y = x ++ v)
    (hs : x.length ≤ w.length ∨ ¬ Opt.Halts tick (cs ++ ds, w)) :
    Opt.runFor tick cs.length (cs ++ ds, w) = some (ds ++ cs, v) := by
  cases fmt
  · exact Upstream.M7N3.Trace.run h ds hw he hs
  · exact Upstream.Paired.Trace.run h ds hw he hs

end Trace

end Upstream.Parity
