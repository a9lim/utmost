/-!
# Return count at the right frontier of T11 and T12

The two letters encode 0 and 010 on the left. A pass returns a
stack with a leading 010 or 0010, or exits to the left. Its two
modes are run simultaneously as we prepend letters. The DFA reads
a stack from the far end. Its label is the number of returns,
capped at 15. The checker verifies the equation for this label by
a finite relation between the input state and the two results.
-/

namespace Decidability.M4N2.Gliders.T11T12

inductive Letter where
  | s | u

abbrev Stack := List Letter
open Letter

abbrev Q (w : Stack) := s :: s :: s :: w
abbrev V (w : Stack) := s :: u :: w

inductive Result (α : Type) where
  | done
  | a (w : α)
  | b (w : α)
  deriving DecidableEq

namespace Result

def map {α β} (f : α → β) : Result α → Result β
  | done => done
  | a x => a (f x)
  | b x => b (f x)

-- Prefixing the right word by 001 or by 01, respectively.
def push {α} (U T : α → α) : Result α → Result α
  | done => done
  | a x => a (U x)
  | b x => b (T x)

def turn {α} (W : α → α) : Result α → Result α
  | done => done
  | a x => b x
  | b x => a (W x)

end Result

def pass : Stack → Result Stack × Result Stack
  | [] => (.done, .done)
  | s :: w => ((pass w).2, (pass w).1.turn V)
  | u :: w => ((pass w).1.push (u :: ·) Q, .a (Q w))

structure Table where
  dfa : Nat → Nat
  rows : Nat → Nat
  size : Nat

namespace Table

variable (t : Table)

-- 11 bits per state, 4 bits for the label.
def U (i : Nat) := (t.dfa (i / 256) >>> (26*(i%256))) % 2048
def S (i : Nat) := (t.dfa (i / 256) >>> (26*(i%256)+11)) % 2048
def label (i : Nat) := (t.dfa (i / 256) >>> (26*(i%256)+22)) % 16
def triple (i : Nat) := t.S (t.S (t.S i))
def pair (i : Nat) := t.S (t.U i)

def read : Stack → Nat
  | [] => 0
  | s :: w => t.S (read w)
  | u :: w => t.U (read w)

-- 16 cannot be a label. Reject any return whose target has
-- count 14, since that would give a finite run of 15 returns.
def bump (n : Nat) := if n = 15 then 15 else if n = 14 then 16 else n + 1

def count : Result Nat → Nat
  | .done => 0
  | .a i => bump (t.label (t.U i))
  | .b i => bump (t.label (t.pair i))

-- Relation rows contain an input state, two images, and two links
-- to other rows, one for each possible letter prepended to the input.
def row (i : Nat) := (t.rows (i / 128) >>> (65*(i%128))) % (2^65)
def src (r : Nat) := r % 2048
def result (r : Nat) : Result Nat :=
  match r % 4 with
  | 0 => .done
  | 1 => .a ((r >>> 2) % 2048)
  | _ => .b ((r >>> 2) % 2048)
def fst (r : Nat) := result (r >>> 11)
def snd (r : Nat) := result (r >>> 24)
def toU (r : Nat) := (r >>> 37) % 16384
def toS (r : Nat) := r >>> 51

def link (i v : Nat) (a b : Result Nat) : Bool :=
  let r := t.row i
  i < t.size && src r == v && decide (fst r = a) && decide (snd r = b)

def checkRow (i : Nat) : Bool :=
  let r := t.row i
  let v := src r
  let h := fst r
  let k := snd r
  t.label v == t.count h &&
    t.link (toU r) (t.U v) (h.push t.U t.triple) (.a (t.triple v)) &&
    t.link (toS r) (t.S v) k (h.turn t.pair)

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => every f n && f n

theorem every_spec {f n} (e : every f n = true) {i} (h : i < n) : f i = true := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨a, b⟩ := Bool.and_eq_true _ _ |>.mp e
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with c | rfl
    · exact ih a c
    · exact b

def block (a : Nat) := every (fun b =>
  let i := 128*a+b
  if i < t.size then t.checkRow i else true) 128

def check := t.link 0 0 .done .done && every t.block (t.size / 128 + 1)

theorem row_ok {t : Table} (ok : t.check = true) {i} (hi : i < t.size) :
    t.checkRow i = true := by
  have g := every_spec (Bool.and_eq_true _ _ |>.mp ok).2
    (show i / 128 < t.size / 128 + 1 by omega)
  have f := every_spec g (Nat.mod_lt i (by decide : 0 < 128))
  simpa only [Nat.div_add_mod, hi, if_true] using f

end Table

end Decidability.M4N2.Gliders.T11T12
