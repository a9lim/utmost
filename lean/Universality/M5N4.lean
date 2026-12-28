import Utmost.Sweep
import Utmost.OptStep

/-!
# A machine with 5 states and 4 symbols for the parity queue

`halts_iff`: the machine

`1LD1LA2LB3LA_1LA2LB1LA3LE_0LA1RC2RD3RC_1RD2RC1RD3RC_---3RC3RC3LE`

runs a cyclic program of two commands on a queue of bits, one command per
visit to its register, and halts exactly when the program deletes from an
empty queue. It has 19 instructions and one halt, at `(E, 0)`.

The program is a cyclic string of commands, `true` for *delete* and `false`
for *push*, with an even number of deletes (`parity cs = false`). Delete
removes the first bit of the queue and halts on an empty queue. Push appends
`token (parity q)` to the queue `q` and then removes its first bit
(`next`). This is haskallcurry's parity queue (`haskallcurry/UTMs`,
`UTMs/Binary13/`, the system of the universal machine with 13 states and
2 symbols) with every append fused to the delete after it, and every bit
complemented: upstream an append adds `1 0 1` when the queue has an even
number of zeros and `0 1 0 1` when it has an odd number, and the tokens here
are those two words complemented, chosen by the parity of the ones. The join
to upstream's theorem is `lean-upstream/Upstream/M5N4.lean`; notes and the
search that found the table are `universality/5x4-architectures.md`.

## The tape

Left to right, between two commands:

    queue           gap        register      end
    bits, last      x … x      bits          x
    first

with the head on the blank right of the end, in state `C` (`qR` here). A bit
`b` is the symbol `1 + b`, and `x` is `3`.

- The *register* holds the program but its current command, `cs.tail`,
  first command nearest the end. A sweep to the left in `A` and `B` writes
  the prefix parities (the states are the parity), so it leaves the register
  in `B` exactly when the register has an odd number of ones, which is when
  the current command is a delete.
- `B` at the gap goes on in `E` (`qZ`) to the first bit of the queue and
  writes an `x` over it, which removes it; with no queue it reads the blank
  and halts.
- `A` at the gap goes on in `A` through the gap and the queue, writing its
  prefix parities as well, and at the blank past the queue writes the first
  cells of a token, chosen by the state it arrives in.
- The way back to the right in `C` and `D` (`qR`, `qE`: the cell before
  was `0`, `1`) writes the difference of each cell with the one before it,
  and an `x` puts it back in `C`. The prefix parities, read back in the other
  direction, come out shifted by one cell: the register becomes the next
  program, the queue loses its first bit, and the token gets its last cell.

So the register needs no separate pointer: a sweep and a return rotate it,
and the parity of the whole register is the command. Every push also
deletes, which is why the system has push-and-delete as one command.
-/

namespace Utmost

namespace M5N4

/-- Standard-format TM (5, 4): `1LD1LA2LB3LA_1LA2LB1LA3LE_0LA1RC2RD3RC_1RD2RC1RD3RC_---3RC3RC3LE` -/
def machine : Utmost.TM 5 4 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 2 => .step ⟨2, by omega⟩ .L ⟨1, by omega⟩
  | 0, 3 => .step ⟨3, by omega⟩ .L ⟨0, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨2, by omega⟩ .L ⟨1, by omega⟩
  | 1, 2 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 3 => .step ⟨3, by omega⟩ .L ⟨4, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 2 => .step ⟨2, by omega⟩ .R ⟨3, by omega⟩
  | 2, 3 => .step ⟨3, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 1 => .step ⟨2, by omega⟩ .R ⟨2, by omega⟩
  | 3, 2 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 3 => .step ⟨3, by omega⟩ .R ⟨2, by omega⟩
  | 4, 0 => .halt
  | 4, 1 => .step ⟨3, by omega⟩ .R ⟨2, by omega⟩
  | 4, 2 => .step ⟨3, by omega⟩ .R ⟨2, by omega⟩
  | 4, 3 => .step ⟨3, by omega⟩ .L ⟨4, by omega⟩
  | _, _ => .halt

/-! ## States and symbols -/

/-- The sweep to the left, as the parity of what it has crossed since the
    last `x`: `A` for `false`, `B` for `true`. -/
def sw (p : Bool) : Fin 5 := if p then 1 else 0

/-- The way back to the right, as the cell it has just left: `C` for
    `false`, `D` for `true`. -/
def bk (p : Bool) : Fin 5 := if p then 3 else 2

abbrev qA : Fin 5 := 0
abbrev qB : Fin 5 := 1
/-- `C`: the way back after a `0` or an `x`, and the state of a turn. -/
abbrev qR : Fin 5 := 2
/-- `D`: the way back after a `1`; on the blank past the queue, the first
    cell of a token. -/
abbrev qE : Fin 5 := 3
/-- `E`: a delete, from the gap to the first bit of the queue. On a blank it
    halts, the only halt. -/
abbrev qZ : Fin 5 := 4

theorem sw_false : sw false = qA := rfl
theorem sw_true : sw true = qB := rfl
theorem bk_false : bk false = qR := rfl

/-- The symbols: the blank `0`, the bits `1` and `2`, and the mark `3`. -/
inductive Sym
  | blank
  | bit (b : Bool)
  | x
  deriving DecidableEq, Repr

open Sym

/-- A symbol as a cell of the tape. -/
def sym : Sym → Fin 4
  | .blank => 0
  | bit false => 1
  | bit true => 2
  | .x => 3

/-- The table on symbols: what is written, the move and the next state, and
    `none` for the halt. -/
def act (q : Fin 5) (a : Sym) : Option (Sym × Dir × Fin 5) :=
  match q.val, a with
  | 0, .blank => some (bit false, .L, qE)
  | 0, bit b => some (bit b, .L, sw b)
  | 0, .x => some (.x, .L, qA)
  | 1, .blank => some (bit false, .L, qA)
  | 1, bit b => some (bit (!b), .L, sw (!b))
  | 1, .x => some (.x, .L, qZ)
  | 2, .blank => some (.blank, .L, qA)
  | 2, bit b => some (bit b, .R, bk b)
  | 2, .x => some (.x, .R, qR)
  | 3, .blank => some (bit false, .R, qE)
  | 3, bit b => some (bit (!b), .R, bk b)
  | 3, .x => some (.x, .R, qR)
  | 4, .blank => none
  | 4, bit _ => some (.x, .R, qR)
  | 4, .x => some (.x, .L, qZ)
  | _, _ => none

/-- `act` is the table of `machine`. -/
theorem act_spec (q : Fin 5) (a : Sym) : machine.trans q (sym a) =
    match act q a with
    | none => .halt
    | some (w, d, q') => .step (sym w) d q' := by
  cases a with
  | blank => revert q; decide
  | bit b => revert q b; decide
  | x => revert q; decide

theorem trans_of_act {q q' : Fin 5} {a w : Sym} {d : Dir} (h : act q a = some (w, d, q')) :
    machine.trans q (sym a) = .step (sym w) d q' := by
  rw [act_spec, h]

theorem act_sw (p b : Bool) : act (sw p) (bit b) = some (bit (p ^^ b), .L, sw (p ^^ b)) := by
  cases p <;> cases b <;> rfl

theorem act_bk (p c : Bool) : act (bk p) (bit c) = some (bit (p ^^ c), .R, bk c) := by
  cases p <;> cases c <;> rfl

theorem act_bk_x (p : Bool) : act (bk p) .x = some (.x, .R, qR) := by
  cases p <;> rfl

/-! ## Configurations on lists of symbols -/

/-- State `q`, `l` left of the head, nearest cell first, the head on the
    first cell of `r`, or on a blank if `r` is empty. -/
def fwd (q : Fin 5) (l r : List Sym) : Config 5 4 :=
  .running q (Tape.atR (l.map sym) (r.map sym))

/-- State `q`, `r` right of the head, the head on the first cell of `l`,
    which is stored nearest cell first; on a blank if `l` is empty. -/
def bwd (q : Fin 5) (l r : List Sym) : Config 5 4 :=
  .running q (Tape.atL (l.map sym) (r.map sym))

variable {q q' : Fin 5} {a w : Sym} {l r : List Sym} {c : Config 5 4}

theorem bwd_cons : bwd q (a :: l) r = fwd q l (a :: r) := rfl

/-- The blank left of what is written. -/
theorem bwd_nil : bwd q [] r = fwd q [] (Sym.blank :: r) := rfl

/-- The blank right of what is written. -/
theorem fwd_nil : fwd q l [] = fwd q l [Sym.blank] := rfl

/-- A step to the right. -/
theorem stepR (h : act q a = some (w, .R, q')) (k : Reaches machine (fwd q' (w :: l) r) c) :
    Reaches machine (fwd q l (a :: r)) c :=
  (Reaches.atR_right machine (trans_of_act h) (l.map sym) (r.map sym)).trans k

/-- A step to the left. -/
theorem stepL (h : act q a = some (w, .L, q')) (k : Reaches machine (bwd q' l (w :: r)) c) :
    Reaches machine (fwd q l (a :: r)) c :=
  (Reaches.atR_left machine (trans_of_act h) (l.map sym) (r.map sym)).trans k

/-- `E` on a blank: the halt. -/
theorem halts_Z (l r : List Sym) : Halts machine (fwd qZ l (Sym.blank :: r)) :=
  ⟨1, rfl⟩

/-! ## Lists of bits -/

/-- The parity of the ones of a list. -/
def parity : List Bool → Bool
  | [] => false
  | b :: t => b ^^ parity t

/-- The parities of the prefixes of a list, after a parity `p`. -/
def integ : Bool → List Bool → List Bool
  | _, [] => []
  | p, b :: t => (p ^^ b) :: integ (p ^^ b) t

/-- Each bit of a list plus the one before it, the first plus `p`. -/
def diff : Bool → List Bool → List Bool
  | _, [] => []
  | p, b :: t => (p ^^ b) :: diff b t

/-- The last bit of `p :: l`. -/
def lastOr : Bool → List Bool → Bool
  | p, [] => p
  | _, b :: t => lastOr b t

theorem parity_append (l₁ l₂ : List Bool) : parity (l₁ ++ l₂) = (parity l₁ ^^ parity l₂) := by
  induction l₁ with
  | nil => simp [parity]
  | cons b t ih => simp [parity, ih]

theorem diff_snoc (p : Bool) (l : List Bool) (y : Bool) :
    diff p (l ++ [y]) = diff p l ++ [lastOr p l ^^ y] := by
  induction l generalizing p with
  | nil => rfl
  | cons b t ih => simp [diff, lastOr, ih]

theorem lastOr_snoc (p : Bool) (l : List Bool) (y : Bool) : lastOr p (l ++ [y]) = y := by
  induction l generalizing p with
  | nil => rfl
  | cons b t ih => exact ih b

/-- The prefix parities, read back from the other end, are the list shifted
    by one. -/
theorem diff_integ (a p b : Bool) (t : List Bool) :
    diff p (integ a (b :: t)).reverse = (p ^^ a ^^ parity (b :: t)) :: t.reverse ∧
      lastOr p (integ a (b :: t)).reverse = (a ^^ b) := by
  induction t generalizing a b with
  | nil =>
    refine ⟨?_, rfl⟩
    show [p ^^ (a ^^ b)] = [p ^^ a ^^ (b ^^ false)]
    cases p <;> cases a <;> cases b <;> rfl
  | cons c t ih =>
    obtain ⟨h₁, h₂⟩ := ih (a ^^ b) c
    have he : (integ a (b :: c :: t)).reverse = (integ (a ^^ b) (c :: t)).reverse ++ [a ^^ b] := by
      simp [integ]
    rw [he, diff_snoc, h₁, h₂, lastOr_snoc]
    refine ⟨?_, rfl⟩
    simp only [List.reverse_cons, List.cons_append, parity]
    generalize parity t = s
    cases p <;> cases a <;> cases b <;> cases c <;> cases s <;> rfl

/-- What a sweep and a return leave of a stretch of bits: the stretch less
    its first bit, then its parity. -/
theorem diff_integ_false (xs : List Bool) :
    (diff false (integ false xs).reverse).reverse = (xs ++ [parity xs]).tail := by
  cases xs with
  | nil => rfl
  | cons b t =>
    rw [(diff_integ false false b t).1]
    simp

/-! ## Sweeps -/

theorem sweep_left (xs : List Bool) (p : Bool) (l r : List Sym) :
    Reaches machine (bwd (sw p) (xs.map bit ++ l) r)
      (bwd (sw (p ^^ parity xs)) l ((integ p xs).reverse.map bit ++ r)) := by
  induction xs generalizing p r with
  | nil => simpa [parity, integ] using Reaches.refl machine (bwd (sw p) l r)
  | cons b t ih =>
    rw [List.map_cons, List.cons_append, bwd_cons]
    refine stepL (act_sw p b) ?_
    have h := ih (p ^^ b) (bit (p ^^ b) :: r)
    simpa [parity, integ, Bool.xor_assoc] using h

theorem sweep_right (ys : List Bool) (p : Bool) (l r : List Sym) :
    Reaches machine (fwd (bk p) l (ys.map bit ++ r))
      (fwd (bk (lastOr p ys)) ((diff p ys).reverse.map bit ++ l) r) := by
  induction ys generalizing p l with
  | nil => exact Reaches.refl machine _
  | cons b t ih =>
    rw [List.map_cons, List.cons_append]
    refine stepR (act_bk p b) ?_
    have h := ih b (bit (p ^^ b) :: l)
    simpa [diff, lastOr] using h

/-- A mark moves to the front of a run of marks. -/
theorem marks_cons (k : Nat) (l : List Sym) :
    List.replicate k Sym.x ++ Sym.x :: l = List.replicate (k + 1) Sym.x ++ l := by
  rw [replicate_append_cons]
  rfl

theorem marks_left (q : Fin 5) (hq : act q .x = some (.x, .L, q)) (k : Nat) (l r : List Sym) :
    Reaches machine (bwd q (List.replicate k Sym.x ++ l) r)
      (bwd q l (List.replicate k Sym.x ++ r)) := by
  induction k generalizing r with
  | zero => exact Reaches.refl machine _
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.cons_append, bwd_cons]
    refine stepL hq ?_
    have h := ih (Sym.x :: r)
    rw [replicate_append_cons] at h
    exact h

theorem marks_right (k : Nat) (l r : List Sym) :
    Reaches machine (fwd qR l (List.replicate k Sym.x ++ r))
      (fwd qR (List.replicate k Sym.x ++ l) r) := by
  induction k generalizing l with
  | zero => exact Reaches.refl machine _
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.cons_append]
    refine stepR (w := .x) (q' := qR) rfl ?_
    have h := ih (Sym.x :: l)
    rw [replicate_append_cons] at h
    exact h

/-- The way back across the gap, from either state of the return. -/
theorem gap_right (p : Bool) (j : Nat) (hj : 1 ≤ j) (l r : List Sym) :
    Reaches machine (fwd (bk p) l (List.replicate j Sym.x ++ r))
      (fwd qR (List.replicate j Sym.x ++ l) r) := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [List.replicate_succ, List.cons_append, List.cons_append]
  refine stepR (act_bk_x p) ?_
  have h := marks_right j (Sym.x :: l) r
  rw [replicate_append_cons] at h
  exact h

/-- A stretch of bits that a sweep from parity `0` has crossed, crossed back
    from `C`: it is the stretch less its first bit, then its parity. -/
theorem back_over (xs : List Bool) (l r : List Sym) : ∃ p,
    Reaches machine (fwd qR l ((integ false xs).reverse.map bit ++ r))
      (fwd (bk p) ((xs ++ [parity xs]).tail.map bit ++ l) r) := by
  have h := sweep_right (integ false xs).reverse false l r
  rw [diff_integ_false] at h
  exact ⟨_, h⟩

/-! ## One command -/

/-- The program `c :: cs` is the register `cs`, read through the end `x`;
    the queue `q` is left of a gap of `j` marks. -/
def tape (reg q : List Bool) (j : Nat) : Tape 4 :=
  Tape.atR ((Sym.x :: (reg.map bit ++ (List.replicate j Sym.x ++ q.map bit))).map sym) []

/-- Between two commands, in `C` on the blank right of the end. -/
def turn (reg q : List Bool) (j : Nat) : Config 5 4 := .running qR (tape reg q j)

theorem turn_eq (reg q : List Bool) (j : Nat) :
    turn reg q j =
      fwd qR (Sym.x :: (reg.map bit ++ (List.replicate j Sym.x ++ q.map bit))) [] := rfl

theorem turn_halted (reg q : List Bool) (j : Nat) : (turn reg q j).isHalted = false := rfl

/-- The first step of a turn, and the sweep across the register. -/
theorem sweep_reg (reg q : List Bool) (j : Nat) :
    Reaches machine (step machine (turn reg q j))
      (bwd (sw (parity reg)) (List.replicate j Sym.x ++ q.map bit)
        ((integ false reg).reverse.map bit ++ [Sym.x, Sym.blank])) := by
  have h0 : step machine (turn reg q j) =
      bwd qA (Sym.x :: (reg.map bit ++ (List.replicate j Sym.x ++ q.map bit))) [Sym.blank] := rfl
  rw [h0, bwd_cons]
  refine stepL (w := .x) (q' := qA) rfl ?_
  have h := sweep_left reg false (List.replicate j Sym.x ++ q.map bit) [Sym.x, Sym.blank]
  rw [Bool.false_xor] at h
  exact h

/-- The way back across the register to the next turn. -/
theorem home (reg : List Bool) (l : List Sym) :
    Reaches machine (fwd qR l ((integ false reg).reverse.map bit ++ [Sym.x, Sym.blank]))
      (fwd qR (Sym.x :: ((reg ++ [parity reg]).tail.map bit ++ l)) []) := by
  obtain ⟨p, h⟩ := back_over reg l [Sym.x, Sym.blank]
  exact h.trans (stepR (act_bk_x p) (Reaches.refl machine _))

/-- One step, then the rest. -/
theorem reaches_one {c₁ c' : Config 5 4} (h : Reaches machine (step machine c₁) c')
    (hc' : c'.isHalted = false) : Opt.Reaches₁ machine.ostep c₁ c' := by
  obtain ⟨k, hk⟩ := h
  refine Opt.reaches₁_ostep machine ⟨k + 1, by omega, ?_⟩ hc'
  rw [← run_eq_iter]
  exact hk

/-- A delete on an empty queue halts. -/
theorem delete_empty (reg : List Bool) (j : Nat) (hr : parity reg = true) (hj : 1 ≤ j) :
    Halts machine (turn reg [] j) := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h := sweep_reg reg [] (j + 1)
  rw [hr, sw_true, List.replicate_succ, List.cons_append, bwd_cons] at h
  have h1 : Reaches machine (turn reg [] (j + 1)) (step machine (turn reg [] (j + 1))) := ⟨1, rfl⟩
  refine Reaches.halts_of h1 (Reaches.halts_of (h.trans (stepL (w := .x) (q' := qZ) rfl
    (marks_left qZ rfl j _ _))) ?_)
  exact halts_Z [] (List.replicate j Sym.x ++ Sym.x ::
    ((integ false reg).reverse.map bit ++ [Sym.x, Sym.blank]))

/-- A delete: the first bit of the queue becomes a mark of the gap. -/
theorem delete (reg : List Bool) (b : Bool) (q : List Bool) (j : Nat) (hr : parity reg = true)
    (hj : 1 ≤ j) :
    Reaches machine (step machine (turn reg (b :: q) j))
      (turn (reg ++ [parity reg]).tail q (j + 1)) := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h := sweep_reg reg (b :: q) (j + 1)
  rw [hr, sw_true, List.replicate_succ, List.cons_append, bwd_cons] at h
  refine h.trans (stepL (w := .x) (q' := qZ) rfl ((marks_left qZ rfl j _ _).trans ?_))
  rw [List.map_cons, bwd_cons]
  refine stepR (w := .x) (q' := qR) rfl ?_
  rw [marks_cons]
  refine (marks_right (j + 1) _ _).trans ((home reg _).trans ?_)
  rw [turn_eq, marks_cons]
  exact Reaches.refl machine _

/-- The cells a push writes on the blank past the queue before it turns, in
    the state the sweep arrives in, nearest first. -/
def opening : Bool → List Bool
  | false => [true, false]
  | true => [false, true, false]

/-- The end of a push's sweep: on the blank past the queue, the first cells
    of the token. -/
theorem start_token (p : Bool) (r : List Sym) :
    Reaches machine (bwd (sw p) [] r) (fwd qR ((opening p).map bit) r) := by
  cases p with
  | false =>
    rw [sw_false, bwd_nil]
    refine stepL (w := bit false) (q' := qE) rfl ?_
    rw [bwd_nil]
    refine stepR (w := bit false) (q' := qE) rfl ?_
    refine stepR (w := bit true) (q' := qR) rfl ?_
    exact Reaches.refl machine _
  | true =>
    rw [sw_true, bwd_nil]
    refine stepL (w := bit false) (q' := qA) rfl ?_
    rw [bwd_nil]
    refine stepL (w := bit false) (q' := qE) rfl ?_
    rw [bwd_nil]
    refine stepR (w := bit false) (q' := qE) rfl ?_
    refine stepR (w := bit true) (q' := qR) rfl ?_
    refine stepR (w := bit false) (q' := qR) rfl ?_
    exact Reaches.refl machine _

/-- The token a push appends after a queue with `p` ones mod 2. -/
def token : Bool → List Bool
  | false => [false, true, false]
  | true => [true, false, true, false]

theorem token_opening (xs : List Bool) (p : Bool) :
    (xs ++ [p]).tail ++ opening p = (xs ++ token p).tail := by
  cases xs <;> cases p <;> simp [opening, token]

/-- A push: append the token and delete the first bit. -/
theorem push (reg q : List Bool) (j : Nat) (hr : parity reg = false) (hj : 1 ≤ j) :
    Reaches machine (step machine (turn reg q j))
      (turn (reg ++ [parity reg]).tail (q ++ token (parity q)).tail j) := by
  have h := sweep_reg reg q j
  rw [hr, sw_false] at h
  refine h.trans ((marks_left qA rfl j _ _).trans ?_)
  have h₁ := sweep_left q false [] (List.replicate j Sym.x ++
    ((integ false reg).reverse.map bit ++ [Sym.x, Sym.blank]))
  rw [List.append_nil, Bool.false_xor, sw_false] at h₁
  refine h₁.trans ((start_token _ _).trans ?_)
  obtain ⟨p, h₂⟩ := back_over q ((opening (parity q)).map bit) (List.replicate j Sym.x ++
    ((integ false reg).reverse.map bit ++ [Sym.x, Sym.blank]))
  refine h₂.trans ((gap_right p j hj _ _).trans ((home reg _).trans ?_))
  rw [turn_eq, ← List.map_append, token_opening]
  exact Reaches.refl machine _

/-! ## The cyclic program -/

/-- One command of the program `c :: cs`, current command first, on the
    queue `q`: `none` is the halt. -/
def next : List Bool × List Bool → Option (List Bool × List Bool)
  | ([], q) => some ([], q)
  | (true :: _, []) => none
  | (true :: cs, _ :: q) => some (cs ++ [true], q)
  | (false :: cs, q) => some (cs ++ [false], (q ++ token (parity q)).tail)

/-- The machine is at a turn of the program `s.1`, which has an even number
    of deletes, with the queue `s.2`. -/
def Rel (s : List Bool × List Bool) (c : Config 5 4) : Prop :=
  parity s.1 = false ∧ s.1 ≠ [] ∧ ∃ j, 1 ≤ j ∧ c = turn s.1.tail s.2 j

theorem parity_tail {c : Bool} {cs : List Bool} (h : parity (c :: cs) = false) :
    parity cs = c := by
  simp only [parity] at h
  revert h
  generalize parity cs = s
  cases c <;> cases s <;> decide

theorem parity_rotate {c : Bool} {cs : List Bool} (h : parity (c :: cs) = false) :
    parity (cs ++ [c]) = false := by
  rw [parity_append, parity_tail h]
  cases c <;> rfl

/-- The machine simulates the cyclic program. -/
theorem simulates : Opt.Simulates next machine.ostep Rel where
  step := by
    rintro ⟨cs, q⟩ c s' ⟨hp, hne, j, hj, rfl⟩ hs
    dsimp only at hp hne
    cases cs with
    | nil => exact absurd rfl hne
    | cons d cs =>
      have hr := parity_tail hp
      cases d with
      | true =>
        cases q with
        | nil => simp [next] at hs
        | cons b q =>
          simp only [next, Option.some.injEq] at hs
          subst hs
          refine ⟨_, ⟨parity_rotate hp, by simp, j + 1, by omega, rfl⟩, ?_⟩
          have h := delete cs b q j hr hj
          rw [hr] at h
          exact reaches_one h (turn_halted _ _ _)
      | false =>
        simp only [next, Option.some.injEq] at hs
        subst hs
        refine ⟨_, ⟨parity_rotate hp, by simp, j, hj, rfl⟩, ?_⟩
        have h := push cs q j hr hj
        rw [hr] at h
        exact reaches_one h (turn_halted _ _ _)
  stop := by
    rintro ⟨cs, q⟩ c ⟨hp, hne, j, hj, rfl⟩ hs
    dsimp only at hp hne
    cases cs with
    | nil => exact absurd rfl hne
    | cons d cs =>
      cases d with
      | false => simp [next] at hs
      | true =>
        cases q with
        | cons b q => simp [next] at hs
        | nil => exact (halts_ostep_iff machine _).mpr (delete_empty cs j (parity_tail hp) hj)

/-- From a turn of the program `cs` (an even number of deletes) on the queue
    `q`, the machine halts exactly when the program deletes from an empty
    queue. -/
theorem halts_iff (cs q : List Bool) (j : Nat) (hp : parity cs = false) (hne : cs ≠ [])
    (hj : 1 ≤ j) :
    HaltsFrom machine qR (tape cs.tail q j) ↔ Opt.Halts next (cs, q) := by
  rw [← simulates.halts_iff (a := (cs, q)) (b := turn cs.tail q j) ⟨hp, hne, j, hj, rfl⟩]
  exact (halts_ostep_iff machine _).symm

/-! ## Runs checked in the kernel -/

/-- Two deletes on the queue `0 1`, and a third on the empty queue: 24
    instructions and the halt. -/
example : HaltsFrom machine qR (tape [true] [false, true] 1) := ⟨25, by decide⟩

example : (run machine 24 (turn [true] [false, true] 1)).isHalted = false := by decide

/-- A push on the empty queue leaves `1 0`; three deletes empty it and the
    fourth halts: 55 instructions and the halt. -/
example : HaltsFrom machine qR (tape [true, true, true, true] [] 1) := ⟨56, by decide⟩

example : (run machine 55 (turn [true, true, true, true] [] 1)).isHalted = false := by decide

end M5N4

end Utmost
