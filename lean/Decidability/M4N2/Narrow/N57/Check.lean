import Decidability.M4N2.Narrow.N57.Pass

/-!
# Checking inverse images of languages under a pass

One DFA with several initial states describes the languages. A row
for mode m relates an input state q to an output state b. It says
that q accepts w exactly when m returns a word accepted by b.
Child indices witness the corresponding rows on the shorter inputs
in the rules of `Eval`. No minimization or search is trusted.
-/

namespace Decidability.M4N2.Narrow.N57

open Mode

structure Table where
  dfa : Nat
  dead : Nat
  full : Nat
  size : Mode → Nat
  rows : Mode → Nat
  roots : Nat
  links : Nat

namespace Table

variable (t : Table)

-- Each DFA entry has a final bit and two 12-bit destinations.
def final (q : Nat) := (t.dfa >>> (25*q)) % 2 == 1
def z (q : Nat) := (t.dfa >>> (25*q+1)) % 4096
def u (q : Nat) := (t.dfa >>> (25*q+13)) % 4096

def accept (q : Nat) : Word → Bool
  | [] => t.final q
  | 0 :: w => accept (t.z q) w
  | 1 :: w => accept (t.u q) w

def value (q : Nat) : Out → Bool
  | none => false
  | some w => t.accept q w

-- Two 12-bit states followed by two or four 10-bit child indices.
def width : Mode → Nat
  | p => 64
  | g | l => 44

def row (m : Mode) (i : Nat) := (t.rows m >>> (width m * i)) % (2^width m)
def src (r : Nat) := r % 4096
def dst (r : Nat) := (r >>> 12) % 4096
def child (r j : Nat) := (r >>> (24+10*j)) % 1024

def link (m : Mode) (i q b : Nat) : Bool :=
  i < t.size m && src (t.row m i) == q && dst (t.row m i) == b

def checkRow (m : Mode) (i : Nat) : Bool :=
  let r := t.row m i
  let q := src r
  let b := dst r
  let z := t.z
  let u := t.u
  let k := child r
  match m with
  | g =>
    !t.final q && !t.final (z q) && !t.final (z (z q)) &&
    u (z q) == t.dead && u q == z (z b) &&
    t.link g (k 0) (u (z (z q))) (z (z (u b))) &&
    t.link l (k 1) (z (z (z q))) (u b)
  | l =>
    !t.final q && t.link l (k 0) (z q) (u b) && t.link p (k 1) (u q) (z (z b))
  | p =>
    !t.final q && !t.final (z q) && !t.final (u q) && !t.final (z (z q)) &&
    u (z q) == t.dead &&
    t.link g (k 0) (u (u q)) (z (z (u b))) &&
    t.link l (k 1) (z (u q)) (u b) &&
    t.link g (k 2) (u (z (z q))) (z (z (z (z b)))) &&
    t.link l (k 3) (z (z (z q))) (z (z b))

def root (n : Nat) := (t.roots >>> (12*n)) % 4096

def checkRoot (n : Nat) : Bool :=
  t.link g ((t.links >>> (10*n)) % 1024) (t.root (n+1)) (t.root n)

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

def check (n : Nat) :=
  !t.final t.dead && t.z t.dead == t.dead && t.u t.dead == t.dead &&
  t.final t.full && t.z t.full == t.full && t.u t.full == t.full &&
  t.root 0 == t.full && t.root (n+1) == t.root n && every t.checkRoot (n+1) &&
  every (t.checkRow g) (t.size g) && every (t.checkRow p) (t.size p) &&
  every (t.checkRow l) (t.size l)

end Table

end Decidability.M4N2.Narrow.N57
