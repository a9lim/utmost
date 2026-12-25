import Utmost.Rank
import Utmost.Symmetry
import Utmost.Family

/-!
# Deciding a whole class from a table of certificates

`Utmost/Rank.lean` decides one machine from a closed set and a rank, and a
`Family` (`Utmost/Family.lean`) decides every machine that passes a test. A
cell of the frontier table is a statement about every machine of a class, and
this file is the step from the two to that. Nothing in it is specific to a
class; a cell's own module supplies data and one kernel computation.

**Codes.** A machine is numbered by reading its table as a number in base
`2·m·n + 1`, one digit per cell (`TM.code`, the same number as `Table::index`
in `src/enumerate.rs`).

**Rows.** `Cell.Row syms F cert pd M` is what has to hold of one machine. It is
settled in one of five ways:

- some symmetry in `syms` takes it to a machine with a smaller code
  (`Cell.lowers`), which is settled in its own row;
- it has no halting transition, so it never halts;
- the family `F` accepts it, and then `F`'s decider is right for it;
- `cert` is a closed set and a rank that pass their checks on it;
- there is no certificate, and `pd` is a decider that a theorem of its own
  says is right for this machine (`Cell.Proved`).

The first four are boolean tests the kernel evaluates. The fifth is for a
machine that needs an argument no certificate of this kind expresses: the
table files a decider under the machine's code, and the theorems come with
the table as one hypothesis.

**The decider.** `Cell.decide` follows the same cases: answer `false`, or
answer as the family does, or move to the smaller machine and carry the start
configuration along, or run `Rank.decide`, or run the decider filed for the
machine. `Cell.decidedBy_of_rows` is its correctness, by induction on the
code. No property of `syms` is used: any list
of symmetries is sound, and the list only determines which rows need a
certificate. With the whole group of the class those are the least machine of
each orbit, the ones the enumerator in `src/enumerate.rs` lists.

**The sweep.** The kernel checks rows by evaluation, and that is where a
cell's build time goes, so it does not visit every code. `Cell.sweep` walks the
tree of tables digit by digit, as the enumerator does. At a node the digits
assigned so far may already show that some symmetry lowers the code of every
table below (`Cell.prunable`), and then the whole subtree is settled by one
lemma (`prunable_sound`). Only the tables that survive to a leaf are tested.
For that the symmetries are also given as they act on digits (`DSym`: a
permutation of the cells and a map of the digits), which the kernel checks
once against the symmetries themselves (`Cell.dsymsOK`).

**Chunks.** A `Cell.Chunk` is a range of codes with the certificates that
range needs, and `Chunk.check` is one sweep clipped to the range, so a table
cut into chunks is checked by independent theorems that can sit in separate
modules. `Cell.decidedBy_of_covered` assembles them.
-/

namespace Utmost

namespace Cell

/-- `a` reduced into `Fin k`. -/
def fin (k : Nat) [NeZero k] (a : Nat) : Fin k :=
  ⟨a % k, Nat.mod_lt a (Nat.pos_of_ne_zero (NeZero.ne k))⟩

theorem fin_val {k : Nat} [NeZero k] (i : Fin k) : fin k i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-! ## Numbers as rows of digits -/

/-- The number whose `k` digits in base `r` are `f 0, …, f (k - 1)`, the first
    the most significant. -/
def pack (r : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => pack r k f * r + f k

/-- Digit `i` of the `k`-digit number `c` in base `r`, counted from the most
    significant. -/
def digit (r k c i : Nat) : Nat :=
  c / r ^ (k - 1 - i) % r

theorem pack_lt {r : Nat} (hr : 0 < r) :
    ∀ (k : Nat) (f : Nat → Nat), (∀ i, i < k → f i < r) → pack r k f < r ^ k
  | 0, _, _ => Nat.lt_succ_self 0
  | k + 1, f, hf => by
    have ih := pack_lt hr k f fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have h1 : pack r k f * r + r ≤ r ^ k * r := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right r ih
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hf k (Nat.lt_succ_self k)) _) h1

/-- `(a · r + b) / r = a` for a digit `b`. -/
private theorem mul_add_div_of_lt {r b : Nat} (a : Nat) (hb : b < r) : (a * r + b) / r = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.lt_of_le_of_lt (Nat.zero_le b) hb),
    Nat.div_eq_of_lt hb, Nat.zero_add]

/-- `(a · r + b) % r = b` for a digit `b`. -/
private theorem mul_add_mod_of_lt {r b : Nat} (a : Nat) (hb : b < r) : (a * r + b) % r = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem digit_pack {r : Nat} :
    ∀ (k : Nat) (f : Nat → Nat), (∀ i, i < k → f i < r) → ∀ i, i < k →
      digit r k (pack r k f) i = f i
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, f, hf, i, hi => by
    have hk := hf k (Nat.lt_succ_self k)
    show (pack r k f * r + f k) / r ^ (k + 1 - 1 - i) % r = f i
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inr heq =>
      subst heq
      rw [Nat.add_sub_cancel, Nat.sub_self, Nat.pow_zero, Nat.div_one]
      exact mul_add_mod_of_lt _ hk
    | inl hlt =>
      have he : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
      rw [he, Nat.pow_succ', ← Nat.div_div_eq_div_mul, mul_add_div_of_lt _ hk]
      exact digit_pack k f (fun j hj => hf j (Nat.lt_succ_of_lt hj)) i hlt

/-- The first `j` digits of a number are its quotient by the place value of
    the rest. -/
theorem pack_add (r : Nat) (f : Nat → Nat) (j : Nat) :
    ∀ k, pack r (j + k) f = pack r j f * r ^ k + pack r k (fun i => f (j + i))
  | 0 => by
    show pack r j f = pack r j f * r ^ 0 + 0
    rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  | k + 1 => by
    show pack r (j + k) f * r + f (j + k) =
      pack r j f * r ^ (k + 1) + (pack r k (fun i => f (j + i)) * r + f (j + k))
    rw [pack_add r f j k, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ, Nat.add_assoc]

/-- Compare two rows of `k` digits, first digit first. Nothing after the first
    difference is looked at, which is what makes this cheaper for the kernel
    than comparing the two numbers. -/
def cmpDigits (f g : Nat → Nat) : Nat → Ordering
  | 0 => .eq
  | k + 1 =>
    match cmpDigits f g k with
    | .lt => .lt
    | .gt => .gt
    | .eq => bif Nat.blt (f k) (g k) then .lt else bif Nat.beq (f k) (g k) then .eq else .gt

/-- Rows of digits compare as the numbers they are digits of. -/
theorem pack_of_cmpDigits {r : Nat} (f g : Nat → Nat) :
    ∀ k : Nat, (∀ i, i < k → f i < r) →
      (cmpDigits f g k = .lt → pack r k f < pack r k g) ∧
        (cmpDigits f g k = .eq → pack r k f = pack r k g)
  | 0, _ => ⟨nofun, fun _ => rfl⟩
  | k + 1, hf => by
    have ih := pack_of_cmpDigits f g k fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have hk := hf k (Nat.lt_succ_self k)
    show (cmpDigits f g (k + 1) = .lt → pack r k f * r + f k < pack r k g * r + g k) ∧
      (cmpDigits f g (k + 1) = .eq → pack r k f * r + f k = pack r k g * r + g k)
    rw [cmpDigits]
    cases hc : cmpDigits f g k with
    | lt =>
      refine ⟨fun _ => ?_, nofun⟩
      have h1 : pack r k f * r + r ≤ pack r k g * r := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right r (ih.1 hc)
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.le_trans h1 (Nat.le_add_right _ _))
    | gt => exact ⟨nofun, nofun⟩
    | eq =>
      rw [ih.2 hc]
      cases hlt : Nat.blt (f k) (g k) with
      | true => exact ⟨fun _ => Nat.add_lt_add_left (Nat.blt_eq.mp hlt) _, nofun⟩
      | false =>
        cases heq : Nat.beq (f k) (g k) with
        | true => exact ⟨nofun, fun _ => by rw [Nat.eq_of_beq_eq_true heq]⟩
        | false => exact ⟨nofun, nofun⟩

theorem cmpDigits_eq_of_forall {f g : Nat → Nat} :
    ∀ k : Nat, (∀ i, i < k → f i = g i) → cmpDigits f g k = .eq
  | 0, _ => rfl
  | k + 1, h => by
    have hk : f k = g k := h k (Nat.lt_succ_self k)
    have h1 : Nat.blt (g k) (g k) = false :=
      Bool.eq_false_iff.mpr fun hc => Nat.lt_irrefl _ (Nat.blt_eq.mp hc)
    rw [cmpDigits, cmpDigits_eq_of_forall k fun i hi => h i (Nat.lt_succ_of_lt hi), hk]
    show (bif Nat.blt (g k) (g k) then Ordering.lt
      else bif Nat.beq (g k) (g k) then Ordering.eq else Ordering.gt) = Ordering.eq
    rw [h1, Nat.beq_refl]
    rfl

/-- Two rows that agree before digit `i` and differ there compare as that
    digit does. -/
theorem cmpDigits_lt_of_first {f g : Nat → Nat} {i : Nat} (heq : ∀ i', i' < i → f i' = g i')
    (hlt : f i < g i) : ∀ k : Nat, i < k → cmpDigits f g k = .lt
  | 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, h => by
    rw [cmpDigits]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hik => rw [cmpDigits_lt_of_first heq hlt k hik]
    | inr hik =>
      subst hik
      rw [cmpDigits_eq_of_forall i heq]
      show (bif Nat.blt (f i) (g i) then Ordering.lt
        else bif Nat.beq (f i) (g i) then Ordering.eq else Ordering.gt) = Ordering.lt
      rw [Nat.blt_eq.mpr hlt]
      rfl

/-! ## Codes of actions -/

/-- The number of action codes: halt and the `2·m·n` steps. -/
def radix (m n : Nat) : Nat :=
  2 * m * n + 1

/-- `0` for left and `1` for right. -/
def dirCode : Dir → Nat
  | .L => 0
  | .R => 1

/-- `0` for halt and `1 + (2·write + [dir = R])·m + next` for a step, as
    `Table::encode` in `src/enumerate.rs`. -/
def actionCode {m n : Nat} : Action m n → Nat
  | .halt => 0
  | .step w d q => (2 * w.val + dirCode d) * m + q.val + 1

/-- The action with a given code. Codes from `radix m n` on are never read. -/
def actionOfCode (m n : Nat) [NeZero m] [NeZero n] : Nat → Action m n
  | 0 => .halt
  | c + 1 =>
    .step (fin n (c / m / 2)) (match c / m % 2 with | 0 => .L | _ => .R) (fin m (c % m))

theorem actionOfCode_code {m n : Nat} [NeZero m] [NeZero n] (a : Action m n) :
    actionOfCode m n (actionCode a) = a := by
  cases a with
  | halt => rfl
  | step w d q =>
    show Action.step (fin n (((2 * w.val + dirCode d) * m + q.val) / m / 2))
        (match ((2 * w.val + dirCode d) * m + q.val) / m % 2 with | 0 => .L | _ => .R)
        (fin m (((2 * w.val + dirCode d) * m + q.val) % m)) = Action.step w d q
    rw [mul_add_div_of_lt _ q.isLt, mul_add_mod_of_lt _ q.isLt, fin_val]
    cases d with
    | L =>
      have h1 : (2 * w.val + dirCode .L) / 2 = w.val := by show (2 * w.val + 0) / 2 = w.val; omega
      have h2 : (2 * w.val + dirCode .L) % 2 = 0 := by show (2 * w.val + 0) % 2 = 0; omega
      rw [h1, h2, fin_val]
      rfl
    | R =>
      have h1 : (2 * w.val + dirCode .R) / 2 = w.val := by show (2 * w.val + 1) / 2 = w.val; omega
      have h2 : (2 * w.val + dirCode .R) % 2 = 1 := by show (2 * w.val + 1) % 2 = 1; omega
      rw [h1, h2, fin_val]
      rfl

theorem actionCode_lt {m n : Nat} (a : Action m n) : actionCode a < radix m n := by
  cases a with
  | halt => exact Nat.succ_pos _
  | step w d q =>
    show (2 * w.val + dirCode d) * m + q.val + 1 < 2 * m * n + 1
    have hd : dirCode d ≤ 1 := by cases d <;> decide
    have hw : 2 * w.val + dirCode d + 1 ≤ 2 * n := by have := w.isLt; omega
    have h1 : (2 * w.val + dirCode d) * m + m ≤ 2 * n * m := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right m hw
    have h2 : 2 * n * m = 2 * m * n := by rw [Nat.mul_assoc, Nat.mul_comm n m, Nat.mul_assoc]
    have := q.isLt
    omega

end Cell

/-! ## Codes of machines -/

/-- The code of cell `i` of a machine, cells in row-major order. -/
def Cell.cellCode {m n : Nat} [NeZero m] [NeZero n] (M : TM m n) (i : Nat) : Nat :=
  Cell.actionCode (M.trans (Cell.fin m (i / n)) (Cell.fin n (i % n)))

/-- The code of a machine: its cells in row-major order as the digits of a
    number in base `Cell.radix m n`, cell `(0, 0)` the most significant. -/
def TM.code {m n : Nat} [NeZero m] [NeZero n] (M : TM m n) : Nat :=
  Cell.pack (Cell.radix m n) (m * n) (Cell.cellCode M)

theorem TM.code_lt {m n : Nat} [NeZero m] [NeZero n] (M : TM m n) :
    M.code < Cell.radix m n ^ (m * n) :=
  Cell.pack_lt (Nat.succ_pos _) _ _ fun _ _ => Cell.actionCode_lt _

/-- The digit of the cell of state `q` and symbol `s`. -/
theorem Cell.cellCode_cell {m n : Nat} [NeZero m] [NeZero n] (M : TM m n) (q : Fin m)
    (s : Fin n) : Cell.cellCode M (q.val * n + s.val) = Cell.actionCode (M.trans q s) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hq : (q.val * n + s.val) / n = q.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt s.isLt, Nat.zero_add]
  have hs : (q.val * n + s.val) % n = s.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
  rw [Cell.cellCode, hq, hs, Cell.fin_val, Cell.fin_val]

theorem Cell.cell_lt {m n : Nat} (q : Fin m) (s : Fin n) : q.val * n + s.val < m * n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left s.isLt _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n q.isLt)

/-- The machine with a given code. -/
def TM.ofCode (m n : Nat) [NeZero m] [NeZero n] (c : Nat) : TM m n where
  trans q s := Cell.actionOfCode m n (Cell.digit (Cell.radix m n) (m * n) c (q.val * n + s.val))

/-- Every machine is the machine of its code. -/
theorem TM.ofCode_code {m n : Nat} [NeZero m] [NeZero n] (M : TM m n) :
    TM.ofCode m n M.code = M := by
  obtain ⟨tr⟩ := M
  refine congrArg TM.mk (funext fun q => funext fun s => ?_)
  show Cell.actionOfCode m n (Cell.digit (Cell.radix m n) (m * n)
    (Cell.pack (Cell.radix m n) (m * n) (Cell.cellCode ⟨tr⟩)) (q.val * n + s.val)) = tr q s
  rw [Cell.digit_pack _ (Cell.cellCode ⟨tr⟩) (fun _ _ => Cell.actionCode_lt _) _ (Cell.cell_lt q s),
    Cell.cellCode_cell, Cell.actionOfCode_code]

/-- Two machines with the same code are the same machine. -/
theorem TM.eq_of_code_eq {m n : Nat} [NeZero m] [NeZero n] {M M' : TM m n}
    (h : M.code = M'.code) : M = M' := by
  rw [← TM.ofCode_code M, ← TM.ofCode_code M', h]

/-- The codes of the machines that share their first `j` digits are one
    block of `radix ^ r` consecutive numbers, `r` the digits left. -/
theorem Cell.code_range {m n : Nat} [NeZero m] [NeZero n] (M : TM m n) (j r : Nat)
    (h : j + r = m * n) :
    Cell.pack (Cell.radix m n) j (Cell.cellCode M) * Cell.radix m n ^ r ≤ M.code ∧
      M.code < (Cell.pack (Cell.radix m n) j (Cell.cellCode M) + 1) * Cell.radix m n ^ r := by
  have hc : M.code = Cell.pack (Cell.radix m n) (j + r) (Cell.cellCode M) := by rw [h]; rfl
  have ht := Cell.pack_lt (Nat.succ_pos (2 * m * n)) r (fun i => Cell.cellCode M (j + i))
    fun _ _ => Cell.actionCode_lt _
  rw [hc, Cell.pack_add, Nat.succ_mul]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ht _⟩

namespace Cell

/-- Whether the symmetry `g` takes `M` to a machine with a smaller code,
    decided cell by cell. -/
def lowers {m n : Nat} [NeZero m] [NeZero n] (g : Symmetry m n) (M : TM m n) : Bool :=
  match cmpDigits (cellCode (g.onTM M)) (cellCode M) (m * n) with
  | .lt => true
  | _ => false

theorem code_lt_of_lowers {m n : Nat} [NeZero m] [NeZero n] {g : Symmetry m n} {M : TM m n}
    (h : lowers g M = true) : (g.onTM M).code < M.code := by
  have hp := pack_of_cmpDigits (r := radix m n) (cellCode (g.onTM M)) (cellCode M) (m * n)
    fun _ _ => actionCode_lt _
  unfold lowers at h
  cases hc : cmpDigits (cellCode (g.onTM M)) (cellCode M) (m * n) with
  | lt => exact hp.1 hc
  | eq => rw [hc] at h; exact absurd h Bool.false_ne_true
  | gt => rw [hc] at h; exact absurd h Bool.false_ne_true

/-! ## Symmetries as data -/

/-- The tables `f` and `g` are inverse permutations of `0 .. k - 1`. -/
def inverse (k : Nat) (f g : List Nat) : Bool :=
  allFin k fun i =>
    Nat.beq (g.getD (f.getD i.val 0 % k) 0 % k) i.val &&
      Nat.beq (f.getD (g.getD i.val 0 % k) 0 % k) i.val

/-- The permutation `i ↦ f[i]` with inverse `i ↦ g[i]`. -/
def permOfTables (k : Nat) [NeZero k] (f g : List Nat) (h : inverse k f g = true) : Perm k where
  toFun i := fin k (f.getD i.val 0)
  invFun i := fin k (g.getD i.val 0)
  left_inv i := by
    have := (Bool.and_eq_true _ _).mp (allFin_eq_true_iff.mp h i)
    exact Fin.ext (Nat.eq_of_beq_eq_true this.1)
  right_inv i := by
    have := (Bool.and_eq_true _ _).mp (allFin_eq_true_iff.mp h i)
    exact Fin.ext (Nat.eq_of_beq_eq_true this.2)

/-- The symmetry that sends state `q` to `st[q]` and symbol `s` to `sy[s]`, and
    reflects the tape if `flip` is set; `stInv` and `syInv` are the inverse
    tables. This is the shape `utmost rank M N --lean` emits. Tables that are
    not inverse to each other, or that move the blank, give the identity,
    which is as sound as any other symmetry and settles no row. -/
def symmetryOfTables (m n : Nat) [NeZero m] [NeZero n] (st stInv sy syInv : List Nat)
    (flip : Bool) : Symmetry m n :=
  if h : inverse m st stInv = true ∧ inverse n sy syInv = true ∧ Nat.beq (sy.getD 0 0 % n) 0 = true
  then
    { states := permOfTables m st stInv h.1
      symbols :=
        { toPerm := permOfTables n sy syInv h.2.1
          map_blank := Fin.ext (Nat.eq_of_beq_eq_true h.2.2) }
      flip := flip }
  else Symmetry.refl m n

/-! ## Rows -/

/-- What settles one machine: a closed set and a rank outside it. -/
structure Cert where
  closed : Mitm
  rank : List Level

/-- Both checks of a certificate on `M`. -/
def Cert.check {m n : Nat} (C : Cert) (M : TM m n) : Bool :=
  C.closed.check M && Rank.check C.closed C.rank M

/-- The family that accepts no machine. -/
def noFamily (m n : Nat) [NeZero n] : Family m n where
  test _ := false
  decide _ _ _ := false
  sound _ h := absurd h Bool.false_ne_true

/-- The machines of any family of a list, decided by the first whose test
    passes. A class lists its families once, and this is the one family its
    table is checked against. -/
def anyFamily {m n : Nat} [NeZero n] : List (Family m n) → Family m n
  | [] => noFamily m n
  | F :: rest => F.or (anyFamily rest)

/-- The test of one machine apart from symmetry: it has no halting transition,
    or the family `F` accepts it, or the certificate of `entry` passes its
    checks, or there is no entry and `proof` says a decider is filed for the
    machine.

    The certificate is checked on the machine of the code it is filed under,
    `TM.ofCode m n e.1`. When the entry is `M`'s that is `M` again, written
    with a numeral from the table in place of whatever expression led to `M`,
    and the checks ask for the machine's transitions thousands of times: the
    kernel evaluates them more than twice as fast this way. -/
def settledB {m n : Nat} [NeZero m] [NeZero n] (F : Family m n) (entry : Option (Nat × Cert))
    (proof : Bool) (M : TM m n) : Bool :=
  !hasHaltTransB M || F.test M ||
    match entry with
    | some e => e.2.check (TM.ofCode m n e.1)
    | none => proof

/-- What has to hold of one machine: a symmetry in `syms` takes it to a
    smaller code, or it has no halting transition, or the family accepts it,
    or its certificate `cert` checks, or it has none and the decider `pd`
    filed for it is right. -/
def Row {m n : Nat} [NeZero m] [NeZero n] (syms : List (Symmetry m n)) (F : Family m n)
    (cert : Option Cert) (pd : Option (Fin m → Tape n → Bool)) (M : TM m n) : Prop :=
  syms.any (fun g => lowers g M) = true ∨ hasHaltTransB M = false ∨ F.test M = true ∨
    match cert, pd with
    | some C, _ => C.check M = true
    | none, some d => MachineDecidedBy M d
    | none, none => False

/-! ## Machines with a theorem of their own -/

/-- The decider filed under code `c` in a list, if any. -/
def lookupP {m n : Nat} :
    List (Nat × (Fin m → Tape n → Bool)) → Nat → Option (Fin m → Tape n → Bool)
  | [], _ => none
  | e :: rest, c => bif Nat.beq e.1 c then some e.2 else lookupP rest c

/-- Every decider of the list is right for the machine it is filed under. The
    list is data and this is the proof that goes with it, so that the decider
    of a class mentions the deciders and not their theorems. -/
def Proved {m n : Nat} [NeZero m] [NeZero n] : List (Nat × (Fin m → Tape n → Bool)) → Prop
  | [] => True
  | e :: rest => (∀ M : TM m n, M.code = e.1 → MachineDecidedBy M e.2) ∧ Proved rest

theorem Proved.nil {m n : Nat} [NeZero m] [NeZero n] :
    Proved ([] : List (Nat × (Fin m → Tape n → Bool))) :=
  trivial

/-- One machine with its decider and its theorem. `hc` is the kernel computing
    the machine's code. This is the shape `utmost rank M N --lean` emits for a
    line of a `--proved` file. -/
theorem Proved.cons {m n : Nat} [NeZero m] [NeZero n] {M₀ : TM m n}
    {d : Fin m → Tape n → Bool} {c : Nat} {rest : List (Nat × (Fin m → Tape n → Bool))}
    (h : MachineDecidedBy M₀ d) (hc : M₀.code = c) (hrest : Proved rest) :
    Proved ((c, d) :: rest) :=
  ⟨fun _ hM => TM.eq_of_code_eq (hM.trans hc.symm) ▸ h, hrest⟩

theorem Proved.lookup {m n : Nat} [NeZero m] [NeZero n] :
    ∀ {l : List (Nat × (Fin m → Tape n → Bool))}, Proved l →
      ∀ {c : Nat} {d : Fin m → Tape n → Bool}, lookupP l c = some d →
        ∀ M : TM m n, M.code = c → MachineDecidedBy M d
  | [], _, c, d, h, _, _ => nomatch h
  | e :: rest, hl, c, d, h, M, hM => by
    have h' : (bif Nat.beq e.1 c then some e.2 else lookupP rest c) = some d := h
    cases hb : Nat.beq e.1 c with
    | true =>
      rw [hb] at h'
      have hd : e.2 = d := Option.some.inj h'
      exact hd ▸ hl.1 M (hM.trans (Nat.eq_of_beq_eq_true hb).symm)
    | false =>
      rw [hb] at h'
      exact Proved.lookup hl.2 h' M hM

/-! ## The decider -/

/-- The decider with a bound on how many times it may move to a smaller
    machine. A machine with no halting transition does not halt, and one the
    family accepts is decided by the family. Otherwise the first symmetry that
    lowers the code is applied to the machine and to the start configuration;
    if there is none, the machine's own certificate decides, or failing that
    the decider filed for it. -/
def decideFuel {m n : Nat} [NeZero m] [NeZero n] (syms : List (Symmetry m n)) (F : Family m n)
    (cert : Nat → Option Cert) (proved : Nat → Option (Fin m → Tape n → Bool)) :
    Nat → TM m n → Fin m → Tape n → Bool
  | 0, _, _, _ => false
  | fuel + 1, M, q, t =>
    match hasHaltTransB M with
    | false => false
    | true =>
      match F.test M with
      | true => F.decide M q t
      | false =>
        match syms.find? (fun g => lowers g M) with
        | some g =>
          decideFuel syms F cert proved fuel (g.onTM M) (g.states.toFun q) (g.onTape t)
        | none =>
          match cert M.code with
          | some C => Rank.decide C.closed C.rank M q t
          | none =>
            match proved M.code with
            | some d => d q t
            | none => false

/-- The decider of a class from its symmetries, its family, its table of
    certificates and its table of deciders. Every move to a smaller machine
    lowers the code, so `M.code + 1` moves are always enough. -/
def decide {m n : Nat} [NeZero m] [NeZero n] (syms : List (Symmetry m n)) (F : Family m n)
    (cert : Nat → Option Cert) (proved : Nat → Option (Fin m → Tape n → Bool))
    (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  decideFuel syms F cert proved (M.code + 1) M q t

private theorem decideFuel_correct {m n : Nat} [NeZero m] [NeZero n]
    (syms : List (Symmetry m n)) (F : Family m n) (cert : Nat → Option Cert)
    (proved : Nat → Option (Fin m → Tape n → Bool))
    (hrow : ∀ M : TM m n, Row syms F (cert M.code) (proved M.code) M) :
    ∀ (fuel : Nat) (M : TM m n), M.code < fuel →
      MachineDecidedBy M (decideFuel syms F cert proved fuel M)
  | 0, M, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, M, h => by
    intro q t
    rw [decideFuel]
    cases hh : hasHaltTransB M with
    | false =>
      have hno := not_halts_of_no_halt_trans M (no_halt_trans_of_hasHaltTransB_false M hh) q t
      exact ⟨fun hf => absurd hf Bool.false_ne_true, fun hhalt => absurd hhalt hno⟩
    | true =>
      cases hF : F.test M with
      | true => exact F.sound M hF q t
      | false =>
        cases hf : syms.find? (fun g => lowers g M) with
        | some g =>
          have hlow : (g.onTM M).code < M.code :=
            code_lt_of_lowers (List.find?_some (p := fun g : Symmetry m n => lowers g M) hf)
          exact machineDecidedBy_of_onTM g
            (decideFuel_correct syms F cert proved hrow fuel (g.onTM M)
              (Nat.lt_of_lt_of_le hlow (Nat.le_of_lt_succ h))) q t
        | none =>
          have hany : syms.any (fun g => lowers g M) = false := by
            rw [List.any_eq_false]
            exact fun g hg => List.find?_eq_none.mp hf g hg
          rcases hrow M with hr | hr | hr | hr
          · exact absurd (hany.symm.trans hr) Bool.false_ne_true
          · exact absurd (hr.symm.trans hh) Bool.false_ne_true
          · exact absurd (hF.symm.trans hr) Bool.false_ne_true
          · cases hc : cert M.code with
            | some C =>
              rw [hc] at hr
              have hC : C.closed.check M = true ∧ Rank.check C.closed C.rank M = true :=
                (Bool.and_eq_true _ _).mp hr
              exact machineDecidedBy_of_rank hC.1 hC.2 q t
            | none =>
              cases hp : proved M.code with
              | some d =>
                rw [hc, hp] at hr
                exact hr q t
              | none =>
                rw [hc, hp] at hr
                exact hr.elim

/-- A table under which every machine has its row decides the class. -/
theorem decidedBy_of_rows {m n : Nat} [NeZero m] [NeZero n]
    (syms : List (Symmetry m n)) (F : Family m n) (cert : Nat → Option Cert)
    (proved : Nat → Option (Fin m → Tape n → Bool))
    (hrow : ∀ M : TM m n, Row syms F (cert M.code) (proved M.code) M) :
    DecidedBy (decide syms F cert proved) :=
  fun M => decideFuel_correct syms F cert proved hrow (M.code + 1) M (Nat.lt_succ_self _)

/-! ## Symmetries on digits

The sweep below compares a table with its image under a symmetry while only
some of its digits are known, so it needs the image digit by digit. Digit `i`
of the image of `M` under `g` is a function (`cmapOf g`) of one digit of `M`
(the one at `srcOf g i`). A `DSym` holds the two as lists, so that the kernel
looks them up instead of working them out from `g` at every node. -/

/-- What a symmetry does to one action. -/
def relabel {m n : Nat} [NeZero n] (g : Symmetry m n) : Action m n → Action m n
  | .halt => .halt
  | .step w d q => .step (g.symbols.toFun w) (bif g.flip then d.flip else d) (g.states.toFun q)

/-- The cell of `M` that lands on cell `i` of its image under `g`. -/
def srcOf {m n : Nat} [NeZero m] [NeZero n] (g : Symmetry m n) (i : Nat) : Nat :=
  (g.states.invFun (fin m (i / n))).val * n + (g.symbols.invFun (fin n (i % n))).val

/-- The digit a cell with digit `d` has after `g`. -/
def cmapOf {m n : Nat} [NeZero m] [NeZero n] (g : Symmetry m n) (d : Nat) : Nat :=
  actionCode (relabel g (actionOfCode m n d))

/-- The image table, digit by digit. -/
theorem cellCode_onTM {m n : Nat} [NeZero m] [NeZero n] (g : Symmetry m n) (M : TM m n)
    (i : Nat) : cellCode (g.onTM M) i = cmapOf g (cellCode M (srcOf g i)) := by
  have h := g.onTM_trans M (g.states.invFun (fin m (i / n))) (g.symbols.invFun (fin n (i % n)))
  rw [g.states.right_inv, g.symbols.right_inv] at h
  rw [srcOf, cellCode_cell, cmapOf, actionOfCode_code, cellCode, h]
  cases M.trans (g.states.invFun (fin m (i / n))) (g.symbols.invFun (fin n (i % n))) <;> rfl

/-- A symmetry as it acts on the digits of a table: digit `i` of the image is
    `cmap[d]`, where `d` is digit `src[i]` of the original. This is the shape
    `utmost rank M N --lean` emits. -/
structure DSym where
  src : List Nat
  cmap : List Nat

/-- `f` holds at `0, …, k - 1`. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allBelow k f

theorem allBelow_spec {f : Nat → Bool} :
    ∀ k : Nat, allBelow k f = true → ∀ d, d < k → f d = true
  | 0, _, d, hd => absurd hd (Nat.not_lt_zero d)
  | k + 1, h, d, hd => by
    have hh : f k = true ∧ allBelow k f = true := (Bool.and_eq_true _ _).mp h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with
    | inl hlt => exact allBelow_spec k hh.2 d hlt
    | inr heq => exact heq ▸ hh.1

/-- The lists of `t` are what `g` does to digits. -/
def DSym.valid {m n : Nat} [NeZero m] [NeZero n] (g : Symmetry m n) (t : DSym) : Bool :=
  allBelow (m * n) (fun i => Nat.beq (t.src.getD i 0) (srcOf g i)) &&
    allBelow (radix m n) (fun d => Nat.beq (t.cmap.getD d 0) (cmapOf g d))

/-- Every digit symmetry of the list is one of the symmetries `syms`. -/
def dsymsOK {m n : Nat} [NeZero m] [NeZero n] (syms : List (Symmetry m n))
    (dsyms : List DSym) : Bool :=
  dsyms.all fun t => syms.any fun g => t.valid g

/-! ## Tables known by their first digits -/

/-- The digits `p`, latest first, are the first digits of the code of `M`. -/
def Agrees {m n : Nat} [NeZero m] [NeZero n] (M : TM m n) : List Nat → Prop
  | [] => True
  | d :: p => d = cellCode M p.length ∧ Agrees M p

theorem Agrees.getD {m n : Nat} [NeZero m] [NeZero n] {M : TM m n} :
    ∀ {p : List Nat}, Agrees M p → ∀ i, i < p.length →
      p.getD (p.length - 1 - i) 0 = cellCode M i
  | [], _, i, hi => absurd hi (Nat.not_lt_zero i)
  | d :: p, h, i, hi => by
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inr heq =>
      subst heq
      have h0 : (d :: p).length - 1 - p.length = 0 := by
        show p.length + 1 - 1 - p.length = 0
        omega
      rw [h0]
      exact h.1
    | inl hlt =>
      have h1 : (d :: p).length - 1 - i = (p.length - 1 - i) + 1 := by
        show p.length + 1 - 1 - i = (p.length - 1 - i) + 1
        omega
      rw [h1]
      exact Agrees.getD h.2 i hlt

/-- Whether the first `j` digits `p` of a table (latest first) already show
    that its image under `t` has a smaller code: scanning from digit `i`, the
    two tables agree until the image has the smaller digit, and every digit
    looked at is among the first `j`. -/
def lowersP (t : DSym) (p : List Nat) (j : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, i =>
    Nat.blt i j && Nat.blt (t.src.getD i 0) j &&
      (Nat.blt (t.cmap.getD (p.getD (j - 1 - t.src.getD i 0) 0) 0) (p.getD (j - 1 - i) 0) ||
        (Nat.beq (t.cmap.getD (p.getD (j - 1 - t.src.getD i 0) 0) 0) (p.getD (j - 1 - i) 0) &&
          lowersP t p j fuel (i + 1)))

theorem lowersP_sound {m n : Nat} [NeZero m] [NeZero n] {g : Symmetry m n} {t : DSym}
    (hv : t.valid g = true) {M : TM m n} {p : List Nat} (hp : Agrees M p)
    (hlen : p.length ≤ m * n) :
    ∀ (fuel i : Nat), (∀ i', i' < i → cellCode (g.onTM M) i' = cellCode M i') →
      lowersP t p p.length fuel i = true → lowers g M = true
  | 0, _, _, h => absurd h Bool.false_ne_true
  | fuel + 1, i, heq, h => by
    have hv' := (Bool.and_eq_true _ _).mp hv
    rw [lowersP] at h
    have h1 := (Bool.and_eq_true _ _).mp h
    have h2 := (Bool.and_eq_true _ _).mp h1.1
    have hi : i < p.length := Nat.blt_eq.mp h2.1
    have hsrc : t.src.getD i 0 = srcOf g i :=
      Nat.eq_of_beq_eq_true (allBelow_spec _ hv'.1 i (Nat.lt_of_lt_of_le hi hlen))
    have hs : srcOf g i < p.length := hsrc ▸ Nat.blt_eq.mp h2.2
    have hcm : t.cmap.getD (cellCode M (srcOf g i)) 0 = cellCode (g.onTM M) i := by
      rw [cellCode_onTM]
      exact Nat.eq_of_beq_eq_true (allBelow_spec _ hv'.2 _ (actionCode_lt _))
    rw [hsrc, hp.getD _ hs, hp.getD i hi, hcm] at h1
    cases (Bool.or_eq_true _ _).mp h1.2 with
    | inl hlt =>
      have hc := cmpDigits_lt_of_first heq (Nat.blt_eq.mp hlt) (m * n)
        (Nat.lt_of_lt_of_le hi hlen)
      unfold lowers
      rw [hc]
    | inr hrest =>
      have h3 := (Bool.and_eq_true _ _).mp hrest
      refine lowersP_sound hv hp hlen fuel (i + 1) (fun i' hi' => ?_) h3.2
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with
      | inl hlt => exact heq i' hlt
      | inr he => exact he ▸ Nat.eq_of_beq_eq_true h3.1

/-- Whether the first `j` digits `p` of a table show that one of the digit
    symmetries lowers its code. `k` is the number of digits of a table. -/
def prunable (dsyms : List DSym) (k : Nat) (p : List Nat) (j : Nat) : Bool :=
  dsyms.any fun t => lowersP t p j k 0

/-- A prefix that is prunable settles every table that starts with it. -/
theorem prunable_sound {m n : Nat} [NeZero m] [NeZero n] {syms : List (Symmetry m n)}
    {dsyms : List DSym} (hok : dsymsOK syms dsyms = true) {M : TM m n} {p : List Nat}
    (hp : Agrees M p) (hlen : p.length ≤ m * n)
    (h : prunable dsyms (m * n) p p.length = true) :
    syms.any (fun g => lowers g M) = true := by
  obtain ⟨t, ht, hl⟩ := List.any_eq_true.mp h
  obtain ⟨g, hg, hv⟩ := List.any_eq_true.mp (List.all_eq_true.mp hok t ht)
  exact List.any_eq_true.mpr
    ⟨g, hg, lowersP_sound hv hp hlen (m * n) 0 (fun _ h0 => absurd h0 (Nat.not_lt_zero _)) hl⟩

/-- The machine whose digits are `p`, latest first. -/
def ofRev (m n : Nat) [NeZero m] [NeZero n] (p : List Nat) : TM m n where
  trans q s := actionOfCode m n (p.getD (m * n - 1 - (q.val * n + s.val)) 0)

theorem ofRev_eq {m n : Nat} [NeZero m] [NeZero n] {M : TM m n} {p : List Nat}
    (hp : Agrees M p) (hlen : p.length = m * n) : ofRev m n p = M := by
  obtain ⟨tr⟩ := M
  refine congrArg TM.mk (funext fun q => funext fun s => ?_)
  have h := hp.getD (q.val * n + s.val) (hlen ▸ cell_lt q s)
  rw [hlen, cellCode_cell] at h
  show actionOfCode m n (p.getD (m * n - 1 - (q.val * n + s.val)) 0) = tr q s
  rw [h, actionOfCode_code]

/-! ## The sweep -/

/-- Walk the tree of tables below the node with digits `p` (latest first, `j`
    of them, with value `c`) and `r` digits to go, and test every table there
    whose code is in `lo .. hi - 1`. A subtree outside that range is skipped,
    and so is one whose prefix is prunable; `leaf` tests a table that is
    reached, given its digits and its code. -/
def sweep (dsyms : List DSym) (leaf : List Nat → Nat → Bool) (rad k lo hi : Nat) :
    Nat → List Nat → Nat → Nat → Bool
  | 0, p, j, c => Nat.blt c lo || Nat.ble hi c || prunable dsyms k p j || leaf p c
  | r + 1, p, j, c =>
    Nat.ble ((c + 1) * rad ^ (r + 1)) lo || Nat.ble hi (c * rad ^ (r + 1)) ||
      prunable dsyms k p j ||
      allBelow rad fun d => sweep dsyms leaf rad k lo hi r (d :: p) (j + 1) (c * rad + d)

theorem sweep_sound {m n : Nat} [NeZero m] [NeZero n] {syms : List (Symmetry m n)}
    {dsyms : List DSym} (hok : dsymsOK syms dsyms = true) {leaf : List Nat → Nat → Bool}
    {lo hi : Nat} {good : TM m n → Prop}
    (hprune : ∀ M : TM m n, syms.any (fun g => lowers g M) = true → good M)
    (hleaf : ∀ (M : TM m n) (p : List Nat), Agrees M p → p.length = m * n →
      leaf p M.code = true → good M) :
    ∀ (r : Nat) (p : List Nat) (c : Nat),
      sweep dsyms leaf (radix m n) (m * n) lo hi r p p.length c = true →
      ∀ M : TM m n, Agrees M p → p.length + r = m * n →
        c = pack (radix m n) p.length (cellCode M) → lo ≤ M.code → M.code < hi → good M
  | 0, p, c, h, M, hp, hlen, hc, hlo, hhi => by
    have hlen' : p.length = m * n := hlen
    have hcode : c = M.code := by rw [hc, hlen']; rfl
    rw [sweep] at h
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · rcases (Bool.or_eq_true _ _).mp h with h | h
      · rcases (Bool.or_eq_true _ _).mp h with h | h
        · exact absurd (hcode ▸ Nat.blt_eq.mp h) (Nat.not_lt.mpr hlo)
        · exact absurd (hcode ▸ Nat.le_of_ble_eq_true h) (Nat.not_le.mpr hhi)
      · exact hprune M (prunable_sound hok hp (Nat.le_of_eq hlen') h)
    · exact hleaf M p hp hlen' (hcode ▸ h)
  | r + 1, p, c, h, M, hp, hlen, hc, hlo, hhi => by
    have hrange := code_range M p.length (r + 1) hlen
    rw [← hc] at hrange
    rw [sweep] at h
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · rcases (Bool.or_eq_true _ _).mp h with h | h
      · rcases (Bool.or_eq_true _ _).mp h with h | h
        · exact absurd (Nat.lt_of_lt_of_le hrange.2 (Nat.le_of_ble_eq_true h)) (Nat.not_lt.mpr hlo)
        · exact absurd (Nat.le_trans (Nat.le_of_ble_eq_true h) hrange.1) (Nat.not_le.mpr hhi)
      · exact hprune M (prunable_sound hok hp (hlen ▸ Nat.le_add_right _ _) h)
    · have hd := allBelow_spec _ h (cellCode M p.length) (actionCode_lt _)
      exact sweep_sound hok hprune hleaf r (cellCode M p.length :: p) _ hd M ⟨rfl, hp⟩
        (by show p.length + 1 + r = m * n; omega) (by rw [hc]; rfl) hlo hhi

/-! ## Chunks -/

/-- The certificate filed under code `c` in a list of entries, if any. -/
def lookup : List (Nat × Cert) → Nat → Option Cert
  | [], _ => none
  | e :: rest, c => bif Nat.beq e.1 c then some e.2 else lookup rest c

/-- The entry filed under code `c`, code and certificate. -/
def lookupE : List (Nat × Cert) → Nat → Option (Nat × Cert)
  | [], _ => none
  | e :: rest, c => bif Nat.beq e.1 c then some e else lookupE rest c

theorem lookupE_some : ∀ {l : List (Nat × Cert)} {c : Nat} {e : Nat × Cert},
    lookupE l c = some e → e.1 = c ∧ lookup l c = some e.2
  | [], _, _, h => nomatch h
  | x :: rest, c, e, h => by
    have h' : (bif Nat.beq x.1 c then some x else lookupE rest c) = some e := h
    show e.1 = c ∧ (bif Nat.beq x.1 c then some x.2 else lookup rest c) = some e.2
    cases hb : Nat.beq x.1 c with
    | true =>
      rw [hb] at h'
      have hx : x = e := Option.some.inj h'
      subst hx
      exact ⟨Nat.eq_of_beq_eq_true hb, rfl⟩
    | false =>
      rw [hb] at h'
      exact lookupE_some h'

theorem lookupE_none : ∀ {l : List (Nat × Cert)} {c : Nat},
    lookupE l c = none → lookup l c = none
  | [], _, _ => rfl
  | x :: rest, c, h => by
    have h' : (bif Nat.beq x.1 c then some x else lookupE rest c) = none := h
    show (bif Nat.beq x.1 c then some x.2 else lookup rest c) = none
    cases hb : Nat.beq x.1 c with
    | true =>
      rw [hb] at h'
      exact nomatch h'
    | false =>
      rw [hb] at h'
      exact lookupE_none h'

/-- One piece of a table: the codes below `hi` that earlier chunks do not
    cover, the certificates of those among them that have one, and the codes
    of those that pass by a theorem of their own instead. -/
structure Chunk where
  hi : Nat
  entries : List (Nat × Cert)
  proved : List Nat

/-- Whether a code is in a list. -/
def memB (c : Nat) : List Nat → Bool
  | [] => false
  | x :: rest => Nat.beq x c || memB c rest

theorem memB_all {c : Nat} {p : Nat → Bool} :
    ∀ {l : List Nat}, memB c l = true → l.all p = true → p c = true
  | [], h, _ => absurd h Bool.false_ne_true
  | x :: rest, h, hall => by
    have h' : (Nat.beq x c || memB c rest) = true := h
    have hall' : (p x && rest.all p) = true := hall
    obtain ⟨hx, hrest⟩ := (Bool.and_eq_true _ _).mp hall'
    rcases (Bool.or_eq_true _ _).mp h' with he | hm
    · exact Nat.eq_of_beq_eq_true he ▸ hx
    · exact memB_all hm hrest

/-- Every row of the chunk that starts at code `lo` passes: one sweep of the
    tree of tables, clipped to the chunk's codes. A machine without a
    certificate passes if the chunk lists its code as one with a theorem of
    its own. The chunk does not mention the class's list of such theorems, so
    a theorem that arrives later changes the one chunk that holds its
    machine; `filedB` ties the codes to the list once for the whole table. -/
def Chunk.check {m n : Nat} [NeZero m] [NeZero n] (dsyms : List DSym) (F : Family m n)
    (lo : Nat) (ch : Chunk) : Bool :=
  sweep dsyms
    (fun p c => settledB F (lookupE ch.entries c) (memB c ch.proved) (ofRev m n p))
    (radix m n) (m * n) lo ch.hi (m * n) [] 0 0

/-- Every code a chunk lists as passing by a theorem has a decider filed
    under it in `proved`. -/
def filedB {m n : Nat} (proved : List (Nat × (Fin m → Tape n → Bool))) : List Chunk → Bool
  | [] => true
  | ch :: rest => ch.proved.all (fun c => (lookupP proved c).isSome) && filedB proved rest

private theorem eq_false_of_not {b : Bool} (h : (!b) = true) : b = false := by
  cases b
  · rfl
  · exact absurd h Bool.false_ne_true

theorem Chunk.check_sound {m n : Nat} [NeZero m] [NeZero n] {syms : List (Symmetry m n)}
    {dsyms : List DSym} (hok : dsymsOK syms dsyms = true) {F : Family m n}
    {proved : List (Nat × (Fin m → Tape n → Bool))} (hproved : Proved proved) {lo : Nat}
    {ch : Chunk} (hfiled : ch.proved.all (fun c => (lookupP proved c).isSome) = true)
    (h : ch.check dsyms F lo = true) (M : TM m n) (hlo : lo ≤ M.code) (hhi : M.code < ch.hi) :
    Row syms F (lookup ch.entries M.code) (lookupP proved M.code) M := by
  refine sweep_sound hok
    (good := fun M => Row syms F (lookup ch.entries M.code) (lookupP proved M.code) M)
    (fun M hM => Or.inl hM) (fun M p hp hlen hl => ?_) (m * n) [] 0 h M trivial
    (Nat.zero_add _) rfl hlo hhi
  show Row syms F (lookup ch.entries M.code) (lookupP proved M.code) M
  rw [ofRev_eq hp hlen] at hl
  unfold settledB at hl
  rcases (Bool.or_eq_true _ _).mp hl with h1 | h3
  · rcases (Bool.or_eq_true _ _).mp h1 with h1 | h2
    · exact Or.inr (Or.inl (eq_false_of_not h1))
    · exact Or.inr (Or.inr (Or.inl h2))
  · refine Or.inr (Or.inr (Or.inr ?_))
    cases he : lookupE ch.entries M.code with
    | some e =>
      rw [he] at h3
      obtain ⟨hcode, hlook⟩ := lookupE_some he
      have h4 : e.2.check (TM.ofCode m n e.1) = true := h3
      rw [hcode, TM.ofCode_code] at h4
      rw [hlook]
      exact h4
    | none =>
      rw [he] at h3
      rw [lookupE_none he]
      have hsome : (lookupP proved M.code).isSome = true := memB_all h3 hfiled
      cases hd : lookupP proved M.code with
      | none =>
        rw [hd] at hsome
        exact absurd hsome Bool.false_ne_true
      | some d => exact hproved.lookup hd M rfl

/-- The table a list of consecutive chunks stands for. -/
def certOf : List Chunk → Nat → Option Cert
  | [], _ => none
  | ch :: rest, c => bif Nat.blt c ch.hi then lookup ch.entries c else certOf rest c

/-- Every chunk of a list that starts at code `lo` passes its check. -/
def Covered {m n : Nat} [NeZero m] [NeZero n] (dsyms : List DSym) (F : Family m n) :
    Nat → List Chunk → Prop
  | _, [] => True
  | lo, ch :: rest => ch.check dsyms F lo = true ∧ Covered dsyms F ch.hi rest

theorem Covered.nil {m n : Nat} [NeZero m] [NeZero n] {dsyms : List DSym} {F : Family m n}
    {lo : Nat} : Covered dsyms F lo [] :=
  trivial

theorem Covered.cons {m n : Nat} [NeZero m] [NeZero n] {dsyms : List DSym} {F : Family m n}
    {lo : Nat} {ch : Chunk} {rest : List Chunk} (h : ch.check dsyms F lo = true)
    (hrest : Covered dsyms F ch.hi rest) : Covered dsyms F lo (ch :: rest) :=
  ⟨h, hrest⟩

/-- Where a list of chunks that starts at code `lo` ends. -/
def upTo : Nat → List Chunk → Nat
  | lo, [] => lo
  | _, ch :: rest => upTo ch.hi rest

theorem rows_of_covered {m n : Nat} [NeZero m] [NeZero n] {syms : List (Symmetry m n)}
    {dsyms : List DSym} (hok : dsymsOK syms dsyms = true) (F : Family m n)
    {proved : List (Nat × (Fin m → Tape n → Bool))} (hproved : Proved proved) :
    ∀ (chunks : List Chunk) (lo : Nat), filedB proved chunks = true → Covered dsyms F lo chunks →
      ∀ M : TM m n, lo ≤ M.code → M.code < upTo lo chunks →
        Row syms F (certOf chunks M.code) (lookupP proved M.code) M
  | [], lo, _, _, M, h1, h2 => absurd h2 (Nat.not_lt.mpr h1)
  | ch :: rest, lo, hfiled, hcov, M, h1, h2 => by
    have hfiled' : (ch.proved.all (fun c => (lookupP proved c).isSome) &&
      filedB proved rest) = true := hfiled
    obtain ⟨hf1, hf2⟩ := (Bool.and_eq_true _ _).mp hfiled'
    show Row syms F (bif Nat.blt M.code ch.hi then lookup ch.entries M.code
      else certOf rest M.code) (lookupP proved M.code) M
    cases hlt : Nat.blt M.code ch.hi with
    | true => exact Chunk.check_sound hok hproved hf1 hcov.1 M h1 (Nat.blt_eq.mp hlt)
    | false =>
      have hc : ch.hi ≤ M.code := Nat.not_lt.mp fun h => by
        rw [Nat.blt_eq.mpr h] at hlt
        exact Bool.noConfusion hlt
      exact rows_of_covered hok F hproved rest ch.hi hf2 hcov.2 M hc h2

/-- Chunks that pass their checks and reach the last code of the class decide
    the class. `proved` holds the deciders of the machines that have a theorem
    of their own in place of a certificate, `hproved` those theorems, and
    `hfiled` says that the codes the chunks list are filed there. -/
theorem decidedBy_of_covered {m n : Nat} [NeZero m] [NeZero n]
    (syms : List (Symmetry m n)) (dsyms : List DSym) (F : Family m n)
    (proved : List (Nat × (Fin m → Tape n → Bool))) (chunks : List Chunk)
    (hok : dsymsOK syms dsyms = true) (hproved : Proved proved)
    (hfiled : filedB proved chunks = true)
    (hcov : Covered dsyms F 0 chunks) (hend : upTo 0 chunks = radix m n ^ (m * n)) :
    DecidedBy (decide syms F (certOf chunks) (lookupP proved)) :=
  decidedBy_of_rows syms F (certOf chunks) (lookupP proved) fun M =>
    rows_of_covered hok F hproved chunks 0 hfiled hcov M (Nat.zero_le _) (hend ▸ M.code_lt)

/-! ## A check of the route by theorem

The class `(1, 1)` has three machines. The one that halts at once is filed
with a decider and a theorem of its own, the other two have no halting
transition, and so the class is decided by one chunk with no certificate in
it. -/

private def haltNow : TM 1 1 where
  trans _ _ := .halt

private theorem haltNow_decided : MachineDecidedBy haltNow (fun _ _ => true) :=
  fun _ _ => ⟨fun _ => ⟨1, rfl⟩, fun _ => rfl⟩

example :
    DecidedBy (decide ([] : List (Symmetry 1 1)) (noFamily 1 1) (certOf [⟨3, [], [0]⟩])
      (lookupP [(0, fun _ _ => true)])) :=
  decidedBy_of_covered [] [] (noFamily 1 1) [(0, fun _ _ => true)] [⟨3, [], [0]⟩] rfl
    (.cons haltNow_decided (by decide +kernel) .nil) (by decide +kernel)
    (.cons (by decide +kernel) .nil) (by decide +kernel)

/-- A chunk that does not list the machine fails: the machine that halts has
    no row. -/
example : Chunk.check [] (noFamily 1 1) 0 ⟨3, [], []⟩ = false := by decide +kernel

/-- And a chunk that lists a code nothing is filed under is caught by
    `filedB`. -/
example : filedB ([] : List (Nat × (Fin 1 → Tape 1 → Bool))) [⟨3, [], [0]⟩] = false := by
  decide +kernel

end Cell

end Utmost
