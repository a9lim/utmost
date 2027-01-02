import Utmost.Sweep
import Utmost.OptStep

/-!
# A moving program and a parity queue on three symbols

The head starts in A on the first digit of a finite register. One blank
separates the register from the data. Both use digits 1 and 2 for bits 0
and 1. Each instruction consumes one bit and advances the separator one
cell. The register gains a neutral leading bit.

A and B integrate with a one-cell delay. On the way back E and F undo
the integration by taking differences of neighbours. The register starts
with carry zero and the data with carry one. These two seeds tell the
return pass whether a separator was created. With no data to consume,
it crosses the register and reaches the left blank in E, the only halt.

`halts_iff` implements any cyclic program of power-of-two length on
any finite queue. The compilation of a universal program is in
`lean-upstream/Upstream/M7N3/`.
-/

namespace Utmost.M7N3

open List
/-- Standard-format TM (7, 3): `1RC1RA1RB_2RD2RB2RA_1LF0RB0RB_1RC0LG0LG_---1LE2LF_0LG2LE1LF_0RA1LG2LG` -/
def machine : Utmost.TM 7 3 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 0, 2 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨2, by omega⟩ .R ⟨3, by omega⟩
  | 1, 1 => .step ⟨2, by omega⟩ .R ⟨1, by omega⟩
  | 1, 2 => .step ⟨2, by omega⟩ .R ⟨0, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨5, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 2, 2 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨6, by omega⟩
  | 3, 2 => .step ⟨0, by omega⟩ .L ⟨6, by omega⟩
  | 4, 0 => .halt
  | 4, 1 => .step ⟨1, by omega⟩ .L ⟨4, by omega⟩
  | 4, 2 => .step ⟨2, by omega⟩ .L ⟨5, by omega⟩
  | 5, 0 => .step ⟨0, by omega⟩ .L ⟨6, by omega⟩
  | 5, 1 => .step ⟨2, by omega⟩ .L ⟨4, by omega⟩
  | 5, 2 => .step ⟨1, by omega⟩ .L ⟨5, by omega⟩
  | 6, 0 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 6, 1 => .step ⟨1, by omega⟩ .L ⟨6, by omega⟩
  | 6, 2 => .step ⟨2, by omega⟩ .L ⟨6, by omega⟩
  | _, _ => .halt

/-- The opcodes are true for delete and false for delete-and-sample. -/
def token : Bool → List Bool
  | true => [true, false]
  | false => [true, true, false]

def parity : List Bool → Bool
  | [] => false
  | b :: w => b ^^ parity w

theorem parity_append (u v : List Bool) : parity (u ++ v) = (parity u ^^ parity v) := by
  induction u with
  | nil => simp [parity]
  | cons b u ih => rw [cons_append, parity, parity, ih, Bool.xor_assoc]

@[simp] theorem parity_token (b : Bool) : parity (token b) = b := by cases b <;> rfl

def update (b : Bool) (w : List Bool) := if b then w else w ++ token (parity w)

abbrev Queue := List Bool × List Bool

def next : Queue → Option Queue
  | (b :: bs, _ :: w) => some (bs ++ [b], update b w)
  | _ => none

/-- All prefix parities, including the seed and the final one. -/
def scan (p : Bool) : List Bool → List Bool
  | [] => [p]
  | x :: u => p :: scan (p ^^ x) u

theorem scan_snoc (p : Bool) (u : List Bool) (c : Bool) :
    scan p (u ++ [c]) = scan p u ++ [p ^^ parity u ^^ c] := by
  induction u generalizing p with
  | nil => simp [scan, parity]
  | cons x u ih =>
    rw [cons_append, scan, scan, ih, cons_append, parity, Bool.xor_assoc p x]

/-! ## Programming the register

The last cell stores the previous command. Successive cells to its left
store successive differences of the backwards periodic stream. Taking
differences a power of two times compares just the endpoints.
-/

namespace Register

abbrev Stream := Nat → Bool
def diff (s : Stream) : Stream := fun i => s i ^^ s (i+1)
def shift (s : Stream) : Stream := fun i => s (i+1)

def row : Nat → Stream → List Bool
  | 0, _ => []
  | n+1, s => row n (diff s) ++ [s 0]

theorem power (d : Nat) (s : Stream) (i : Nat) :
    iter diff (2^d) s i = (s i ^^ s (i+2^d)) := by
  induction d generalizing s i with
  | zero => rfl
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_two, iter_add, ih, ih, ih, Nat.add_assoc,
      ← Bool.xor_assoc, Bool.xor_assoc (s i), Bool.xor_self, Bool.xor_false]

theorem advance (n : Nat) (s : Stream) (h : iter diff n s 0 = false) :
    scan false (row n (shift s)) = false :: row n s ∧ parity (row n (shift s)) = s 0 := by
  induction n generalizing s with
  | zero => exact ⟨rfl, h.symm⟩
  | succ n ih =>
    obtain ⟨hi, hp⟩ := ih (diff s) h
    have hc : (diff s 0 ^^ shift s 0) = s 0 := by simp [diff, shift]
    rw [row, row, show diff (shift s) = shift (diff s) from rfl, scan_snoc, parity_append, hi, hp]
    simp [hc, parity]

def stream (w : List Bool) : Stream := fun i => w[i % w.length]?.getD false

theorem rotate (b : Bool) (bs : List Bool) :
    stream (bs ++ [b]) = shift (stream (b :: bs)) := by
  funext i
  simp only [stream, shift, length_append, length_cons, length_nil]
  have hi : i % (bs.length+1) < bs.length+1 := Nat.mod_lt i (Nat.succ_pos bs.length)
  rw [← Nat.mod_add_mod i (bs.length+1) 1]
  by_cases h : i % (bs.length+1) < bs.length
  · rw [Nat.mod_eq_of_lt (by omega : i % (bs.length+1)+1 < bs.length+1),
      getElem?_append_left h, getElem?_cons_succ]
  · have he : i % (bs.length+1) = bs.length := by omega
    rw [he, Nat.mod_self, getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

def encode (cs : List Bool) := row cs.length (stream cs.reverse)

theorem cyclic (d : Nat) (b : Bool) (bs : List Bool) (h : bs.length + 1 = 2^d) :
    scan false (encode (b :: bs)) = false :: encode (bs ++ [b]) ∧
    parity (encode (b :: bs)) = b := by
  let s := stream (b :: bs.reverse)
  have he : iter diff (2^d) s 0 = false := by
    rw [power]
    simp [s, stream, h]
  have hs : s 0 = b := by simp [s, stream]
  simp only [encode, length_cons, length_append, length_nil, reverse_cons, reverse_append,
    rotate, h]
  exact ⟨(advance _ s he).1, (advance _ s he).2.trans hs⟩

end Register

/-! ## The two sweeps -/

def digit (b : Bool) : Fin 3 := if b then 2 else 1

abbrev Cells := List (Fin 3)
def bits (u : List Bool) : Cells := u.map digit

def forward (p : Bool) : Fin 7 := if p then 1 else 0
def dispatch (p : Bool) : Fin 7 := if p then 3 else 2
def backward (p : Bool) : Fin 7 := if p then 5 else 4

abbrev right (q : Fin 7) (l r : Cells) : Config 7 3 := .running q (Tape.atR l r)
abbrev left (q : Fin 7) (l r : Cells) : Config 7 3 := .running q (Tape.atL l r)

theorem read_digit (p x : Bool) : machine.trans (forward p) (digit x) =
    .step (digit p) .R (forward (p ^^ x)) := by cases p <;> cases x <;> rfl

theorem read_blank (p : Bool) : machine.trans (forward p) 0 =
    .step (digit p) .R (dispatch p) := by cases p <;> rfl

theorem difference (p x : Bool) : machine.trans (backward p) (digit x) =
    .step (digit (x ^^ p)) .L (backward x) := by cases p <;> cases x <;> rfl

/-- The gap and the implicit blank at the end of the data both finish
a scan. Separating the first step witnesses positive simulation time. -/
theorem integrate (p : Bool) (u : List Bool) (l z : Cells) (hz : z.headD 0 = 0) :
    Reaches machine (step machine (right (forward p) l (bits u ++ z)))
      (right (dispatch (p ^^ parity u)) ((bits (scan p u)).reverse ++ l) z.tail) := by
  induction u generalizing p l with
  | nil =>
    simp only [parity, Bool.xor_false, scan, bits, map_nil, nil_append, map_cons,
      reverse_cons, reverse_nil, singleton_append]
    apply Reaches.of_eq
    cases z with
    | nil => exact step_atR_right machine (read_blank p) l []
    | cons a r =>
      change a = 0 at hz
      subst a
      exact step_atR_right machine (read_blank p) l r
  | cons x u ih =>
    simp only [bits, map_cons, cons_append, scan, reverse_cons, append_assoc,
      parity, ← Bool.xor_assoc, right]
    rw [step_atR_right machine (read_digit p x)]
    exact (Reaches.of_step rfl).trans (ih _ _)

/-- Undo the integration, leaving one extra bit at the far end. -/
theorem undo (p k : Bool) (u : List Bool) (l r : Cells) :
    Reaches machine (left (backward k) ((bits (scan p u)).reverse ++ l) r)
      (left (backward p) l (bits u ++ digit ((p ^^ parity u) ^^ k) :: r)) := by
  induction u generalizing p l with
  | nil =>
    rw [parity, Bool.xor_false]
    exact Reaches.atL_left machine (difference k p) l r
  | cons x u ih =>
    simp only [bits, map_cons, cons_append, scan, reverse_cons, append_assoc,
      parity, ← Bool.xor_assoc]
    have h := Reaches.atL_left machine (difference (p ^^ x) p) l
      (bits u ++ digit (p ^^ x ^^ parity u ^^ k) :: r)
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at h
    exact (ih (p ^^ x) (digit p :: l)).trans h

/-- C closes immediately. D writes another digit and passes to C. -/
theorem close (p : Bool) (u : List Bool) (l : Cells) :
    Reaches machine (right (dispatch (p ^^ parity u)) ((bits (scan p u)).reverse ++ l) [])
      (left (backward p) l (bits (u ++ token (!(p ^^ parity u))))) := by
  generalize he : (p ^^ parity u) = a
  let z := (bits (scan p u)).reverse ++ l
  simp only [bits, map_append]
  cases a with
  | false =>
    have h := undo p true u l [1]
    rw [he] at h
    exact (Reaches.atR_nil_left machine (q := 2) (w := 1) (q' := 5) rfl z).trans h
  | true =>
    have h := undo p false u l [2, 1]
    rw [he] at h
    exact (Reaches.atR_right machine (q := 3) (a := 0) (w := 1) (q' := 2) rfl z []).trans
      ((Reaches.atR_nil_left machine (q := 2) (w := 1) (q' := 5) rfl (1 :: z)).trans
        ((Reaches.atL_left machine (difference true false) z [1]).trans h))

theorem sample (u : List Bool) (l : Cells) :
    Reaches machine (right 1 (0 :: l) (bits u))
      (left 6 l (0 :: bits (u ++ token (parity u)))) := by
  have h := integrate true u (0 :: l) [] rfl
  rw [append_nil] at h
  have g := close true u (0 :: l)
  rw [Bool.true_xor, Bool.not_not] at g
  rw [Bool.true_xor] at h
  exact (Reaches.of_step rfl).trans (h.trans (g.trans
    (Reaches.atL_left machine (q := 5) (a := 0) (w := 0) (q' := 6) rfl l _)))

theorem consume (b x : Bool) (w : List Bool) (l : Cells) :
    Reaches machine (right (dispatch b) l (bits (x :: w)))
      (left 6 l (0 :: bits (update b w))) := by
  cases b with
  | false =>
    have h : machine.trans 2 (digit x) = .step 0 .R 1 := by cases x <;> rfl
    exact (Reaches.atR_right machine h l (bits w)).trans (sample w l)
  | true =>
    have h : machine.trans 3 (digit x) = .step 0 .L 6 := by cases x <;> rfl
    exact Reaches.atR_left machine h l (bits w)

/-- Before the first command the zipper has no cells on the left.
Afterwards it holds one explicit blank there. -/
def pad (p : Bool) : Cells := if p then [0] else []

theorem rewind (p : Bool) (u : List Bool) (z : Cells) :
    Reaches machine (left 6 ((bits u).reverse ++ pad p) z)
      (right 0 [0] (bits u ++ z)) := by
  rw [← reverse_reverse u]
  generalize u.reverse = v
  induction v generalizing z with
  | nil =>
    cases p <;> exact Reaches.atL_right machine (q := 6) (a := 0) (w := 0) (q' := 0) rfl [] z
  | cons x v ih =>
    have h : machine.trans 6 (digit x) = .step (digit x) .L 6 := by cases x <;> rfl
    rw [reverse_cons, bits, map_append, reverse_append, map_singleton, append_assoc, append_assoc]
    exact (Reaches.atL_left machine h ((bits v.reverse).reverse ++ pad p) z).trans (ih _)

def turn (p : Bool) (u w : List Bool) := right 0 (pad p) (bits u ++ 0 :: bits w)

theorem advance (p : Bool) (u : List Bool) (x : Bool) (w : List Bool) :
    Opt.Reaches₁ machine.ostep (turn p u (x :: w))
      (turn true (scan false u) (update (parity u) w)) := by
  have h := integrate false u (pad p) (0 :: bits (x :: w)) rfl
  rw [Bool.false_xor] at h
  exact Opt.reaches₁_ostep machine (Reaches.iter_pos rfl
    (h.trans ((consume _ x w _).trans (rewind _ _ _)))) rfl

theorem empty (p : Bool) (u : List Bool) : Halts machine (turn p u []) := by
  have h := integrate false u (pad p) [0] rfl
  have g := (Reaches.of_step rfl).trans (h.trans (close false u _))
  apply g.halts_of
  cases p <;> exact ⟨1, rfl⟩

/-! ## The queue simulation -/

def input (cs w : List Bool) := bits (Register.encode cs) ++ 0 :: bits w

def atCommand (d : Nat) (s : Queue) (c : Config 7 3) : Prop :=
  s.1.length = 2^d ∧ ∃ (p : Bool) (n : Nat), c =
    turn p (replicate n false ++ Register.encode s.1) s.2

theorem neutral (n : Nat) (u : List Bool) :
    scan false (replicate n false ++ u) = replicate n false ++ scan false u ∧
    parity (replicate n false ++ u) = parity u := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [replicate_succ, cons_append, scan, parity, Bool.false_xor, Bool.false_xor, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

theorem simulates (d : Nat) : Opt.Simulates next machine.ostep (atCommand d) where
  step := by
    rintro ⟨cs, w⟩ _ s' ⟨hl, p, n, rfl⟩ hs
    cases cs with
    | nil => contradiction
    | cons b bs =>
      cases w with
      | nil => contradiction
      | cons x w =>
        change bs.length + 1 = 2^d at hl
        have h := advance p (replicate n false ++ Register.encode (b :: bs)) x w
        obtain ⟨hc, hp⟩ := Register.cyclic d b bs hl
        rw [(neutral _ _).1, (neutral _ _).2, hc, hp, replicate_append_cons, ← cons_append, ← replicate_succ] at h
        cases hs
        exact ⟨_, ⟨by simpa using hl, true, n+1, rfl⟩, h⟩
  stop := by
    rintro ⟨cs, w⟩ _ ⟨hl, p, n, rfl⟩ hs
    apply (halts_ostep_iff _ _).mpr
    cases cs with
    | nil => exact False.elim ((Nat.ne_of_gt (Nat.two_pow_pos d)) hl.symm)
    | cons b bs =>
      cases w with
      | nil => exact empty _ _
      | cons => contradiction

theorem halts_iff {d : Nat} {cs : List Bool} (hl : cs.length = 2^d) (w : List Bool) :
    HaltsFrom machine 0 (Tape.ofList (input cs w)) ↔ Opt.Halts next (cs, w) := by
  have he : Tape.ofList (input cs w) = Tape.atR [] (input cs w) := by
    cases input cs w <;> rfl
  rw [he, HaltsFrom, ← halts_ostep_iff]
  exact (simulates d).halts_iff (a := (cs, w)) ⟨hl, false, 0, rfl⟩

/-- One sample followed by three deletes. On data 10 the run visits
every table entry, including the halt on step 194. -/
example : input [false,true,true,true] [true,false] = [2,1,1,2,0,2,1] := rfl

set_option maxRecDepth 8192 in
example :
    let c := Config.running (m := 7) (n := 3) 0 (Tape.ofList [2,1,1,2,0,2,1])
    (run machine 193 c).isHalted = false ∧ (run machine 194 c).isHalted = true := by
  exact ⟨rfl,rfl⟩

end Utmost.M7N3
