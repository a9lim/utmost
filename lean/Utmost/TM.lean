namespace Utmost

/-- Head movement direction on a 1D bi-infinite tape. -/
inductive Dir where
  | L
  | R
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Transition action for an `m`-state, `n`-symbol Turing machine. -/
inductive Action (m n : Nat) where
  | halt
  | step (write : Fin n) (dir : Dir) (next : Fin m)
  deriving DecidableEq, Repr, BEq

/-- Deterministic single-tape Turing machine with `m` states and `n` symbols.
    State `0` is the default start state (`A`); symbol `0` is the blank symbol. -/
structure TM (m n : Nat) where
  trans : Fin m → Fin n → Action m n

/-- The blank symbol `0 : Fin n`. -/
def blank (n : Nat) [NeZero n] : Fin n :=
  ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩

/-- Finite-support bi-infinite tape represented as a zipper.
    Cells beyond `left` and `right` are implicitly `blank n` (`0`).
    `left` is stored nearest-cell-first; `right` is stored nearest-cell-first. -/
structure Tape (n : Nat) where
  left : List (Fin n)
  head : Fin n
  right : List (Fin n)
  deriving DecidableEq, Repr, BEq

namespace Tape

/-- All-blank tape. -/
def blank {n : Nat} [NeZero n] : Tape n :=
  { left := [], head := Utmost.blank n, right := [] }

/-- Finite input word placed starting under the head, extending right on a blank tape. -/
def ofList {n : Nat} [NeZero n] : List (Fin n) → Tape n
  | [] => Tape.blank
  | x :: xs => { left := [], head := x, right := xs }

/-- Move the tape head one cell left. -/
def moveLeft {n : Nat} [NeZero n] (t : Tape n) : Tape n :=
  match t.left with
  | [] => { left := [], head := Utmost.blank n, right := t.head :: t.right }
  | l :: ls => { left := ls, head := l, right := t.head :: t.right }

/-- Move the tape head one cell right. -/
def moveRight {n : Nat} [NeZero n] (t : Tape n) : Tape n :=
  match t.right with
  | [] => { left := t.head :: t.left, head := Utmost.blank n, right := [] }
  | r :: rs => { left := t.head :: t.left, head := r, right := rs }

/-- Move the tape head in direction `d`. -/
def move {n : Nat} [NeZero n] (d : Dir) (t : Tape n) : Tape n :=
  match d with
  | .L => t.moveLeft
  | .R => t.moveRight

end Tape

/-- Machine configuration: either halted with final tape or running in state `q`. -/
inductive Config (m n : Nat) where
  | halted (tape : Tape n)
  | running (state : Fin m) (tape : Tape n)
  deriving DecidableEq, Repr, BEq

def Config.isHalted {m n : Nat} : Config m n → Bool
  | .halted _ => true
  | .running _ _ => false

/-- Single deterministic step. Taking `.halt` transitions `.running q t` to
    `.halted t` in one step without modifying the tape. -/
def step {m n : Nat} [NeZero n] (M : TM m n) : Config m n → Config m n
  | .halted t => .halted t
  | .running q t =>
    match M.trans q t.head with
    | .halt => .halted t
    | .step w d q' => .running q' (Tape.move d { t with head := w })

/-- Iterate `step` exactly `k` times. -/
def run {m n : Nat} [NeZero n] (M : TM m n) : Nat → Config m n → Config m n
  | 0, c => c
  | k + 1, c => run M k (step M c)

end Utmost
