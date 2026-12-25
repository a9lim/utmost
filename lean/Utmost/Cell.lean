import Utmost.Rank
import Utmost.Symmetry

/-!
# Deciding a whole class from a table of certificates

`Utmost/Rank.lean` decides one machine from a closed set and a rank. A cell of
the frontier table is a statement about every machine of a class, and this
file is the step from the one to the other. Nothing in it is specific to a
class; a cell's own module supplies data and one kernel computation.

**Codes.** A machine is numbered by reading its table as a number in base
`2·m·n + 1`, one digit per cell (`TM.code`, the same number as `Table::index`
in `src/enumerate.rs`). `TM.ofCode` reads a machine back, and
`TM.ofCode_code` says nothing is lost, so a statement about every code below
`(2·m·n + 1) ^ (m·n)` is a statement about every machine.

**Rows.** `Cell.rowOK syms cert c` is the test one code has to pass. The
machine with code `c` is settled in one of three ways:

- it has no halting transition, so it never halts;
- some symmetry in `syms` takes it to a machine with a smaller code
  (`Cell.lowers`), which is settled in its own row;
- `cert` is a closed set and a rank that pass their checks on it.

**The decider.** `Cell.decide` follows the same three cases: answer `false`,
or move to the smaller machine and carry the start configuration along, or run
`Rank.decide`. `Cell.decidedBy_of_rows` is its correctness, by induction on
the code. No property of `syms` is used: any list of symmetries is sound, and
the list only determines which rows need a certificate. With the whole group
of the class those are the least machine of each orbit, the ones the
enumerator in `src/enumerate.rs` lists.

**Chunks.** The kernel checks rows by evaluating `rowOK`, and that is where a
cell's build time goes. A `Cell.Chunk` is a range of codes with the
certificates that range needs, and `Chunk.check` is one evaluation, so a table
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

/-- The machine with a given code. -/
def TM.ofCode (m n : Nat) [NeZero m] [NeZero n] (c : Nat) : TM m n where
  trans q s := Cell.actionOfCode m n (Cell.digit (Cell.radix m n) (m * n) c (q.val * n + s.val))

theorem TM.code_lt {m n : Nat} [NeZero m] [NeZero n] (M : TM m n) :
    M.code < Cell.radix m n ^ (m * n) :=
  Cell.pack_lt (Nat.succ_pos _) _ _ fun _ _ => Cell.actionCode_lt _

/-- Every machine is the machine of its code. -/
theorem TM.ofCode_code {m n : Nat} [NeZero m] [NeZero n] (M : TM m n) :
    TM.ofCode m n M.code = M := by
  obtain ⟨tr⟩ := M
  refine congrArg TM.mk (funext fun q => funext fun s => ?_)
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hlt : q.val * n + s.val < m * n :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left s.isLt _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n q.isLt)
  have hq : (q.val * n + s.val) / n = q.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt s.isLt, Nat.zero_add]
  have hs : (q.val * n + s.val) % n = s.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
  show Cell.actionOfCode m n (Cell.digit (Cell.radix m n) (m * n)
    (Cell.pack (Cell.radix m n) (m * n) (Cell.cellCode ⟨tr⟩)) (q.val * n + s.val)) = tr q s
  rw [Cell.digit_pack _ (Cell.cellCode ⟨tr⟩) (fun _ _ => Cell.actionCode_lt _) _ hlt, Cell.cellCode,
    Cell.actionOfCode_code, hq, hs, Cell.fin_val, Cell.fin_val]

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

/-- The test of one code: the machine with code `c` has no halting transition,
    or a symmetry in `syms` takes it to a smaller code, or `cert` passes its
    checks on it. -/
def rowOK {m n : Nat} [NeZero m] [NeZero n] (syms : List (Symmetry m n)) (cert : Option Cert)
    (c : Nat) : Bool :=
  !hasHaltTransB (TM.ofCode m n c) ||
    syms.any (fun g => lowers g (TM.ofCode m n c)) ||
    match cert with
    | some C => C.check (TM.ofCode m n c)
    | none => false

/-! ## The decider -/

/-- The decider with a bound on how many times it may move to a smaller
    machine. A machine with no halting transition does not halt. Otherwise the
    first symmetry that lowers the code is applied to the machine and to the
    start configuration; if there is none, the machine's own certificate
    decides. -/
def decideFuel {m n : Nat} [NeZero m] [NeZero n] (syms : List (Symmetry m n))
    (cert : Nat → Option Cert) : Nat → TM m n → Fin m → Tape n → Bool
  | 0, _, _, _ => false
  | fuel + 1, M, q, t =>
    match hasHaltTransB M with
    | false => false
    | true =>
      match syms.find? (fun g => lowers g M) with
      | some g => decideFuel syms cert fuel (g.onTM M) (g.states.toFun q) (g.onTape t)
      | none =>
        match cert M.code with
        | some C => Rank.decide C.closed C.rank M q t
        | none => false

/-- The decider of a class from its symmetries and its table of certificates.
    Every move to a smaller machine lowers the code, so `M.code + 1` moves are
    always enough. -/
def decide {m n : Nat} [NeZero m] [NeZero n] (syms : List (Symmetry m n))
    (cert : Nat → Option Cert) (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  decideFuel syms cert (M.code + 1) M q t

private theorem decideFuel_correct {m n : Nat} [NeZero m] [NeZero n]
    (syms : List (Symmetry m n)) (cert : Nat → Option Cert)
    (hrow : ∀ c, c < radix m n ^ (m * n) → rowOK syms (cert c) c = true) :
    ∀ (fuel : Nat) (M : TM m n), M.code < fuel → MachineDecidedBy M (decideFuel syms cert fuel M)
  | 0, M, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, M, h => by
    intro q t
    rw [decideFuel]
    cases hh : hasHaltTransB M with
    | false =>
      have hno := not_halts_of_no_halt_trans M (no_halt_trans_of_hasHaltTransB_false M hh) q t
      exact ⟨fun hf => absurd hf Bool.false_ne_true, fun hhalt => absurd hhalt hno⟩
    | true =>
      cases hf : syms.find? (fun g => lowers g M) with
      | some g =>
        have hlow : (g.onTM M).code < M.code :=
          code_lt_of_lowers (List.find?_some (p := fun g : Symmetry m n => lowers g M) hf)
        exact machineDecidedBy_of_onTM g
          (decideFuel_correct syms cert hrow fuel (g.onTM M)
            (Nat.lt_of_lt_of_le hlow (Nat.le_of_lt_succ h))) q t
      | none =>
        have hany : syms.any (fun g => lowers g M) = false := by
          rw [List.any_eq_false]
          exact fun g hg => List.find?_eq_none.mp hf g hg
        have hr := hrow M.code M.code_lt
        rw [rowOK.eq_def, TM.ofCode_code, hh, hany] at hr
        cases hc : cert M.code with
        | none =>
          rw [hc] at hr
          exact absurd hr Bool.false_ne_true
        | some C =>
          rw [hc] at hr
          have hC : C.closed.check M = true ∧ Rank.check C.closed C.rank M = true :=
            (Bool.and_eq_true _ _).mp hr
          exact machineDecidedBy_of_rank hC.1 hC.2 q t

/-- A table of certificates whose every row passes decides the class. -/
theorem decidedBy_of_rows {m n : Nat} [NeZero m] [NeZero n]
    (syms : List (Symmetry m n)) (cert : Nat → Option Cert)
    (hrow : ∀ c, c < radix m n ^ (m * n) → rowOK syms (cert c) c = true) :
    DecidedBy (decide syms cert) :=
  fun M => decideFuel_correct syms cert hrow (M.code + 1) M (Nat.lt_succ_self _)

/-! ## Chunks -/

/-- `p` holds at `lo, …, lo + len - 1`. -/
def allFrom (p : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | lo, len + 1 => p lo && allFrom p (lo + 1) len

theorem allFrom_spec {p : Nat → Bool} :
    ∀ (len lo : Nat), allFrom p lo len = true → ∀ c, lo ≤ c → c < lo + len → p c = true
  | 0, lo, _, c, h1, h2 => absurd h2 (Nat.not_lt.mpr h1)
  | len + 1, lo, h, c, h1, h2 => by
    have hh : p lo = true ∧ allFrom p (lo + 1) len = true := (Bool.and_eq_true _ _).mp h
    cases Nat.eq_or_lt_of_le h1 with
    | inl heq => exact heq ▸ hh.1
    | inr hlt => exact allFrom_spec len (lo + 1) hh.2 c hlt (by omega)

/-- The certificate filed under code `c` in a list of entries, if any. -/
def lookup : List (Nat × Cert) → Nat → Option Cert
  | [], _ => none
  | e :: rest, c => bif Nat.beq e.1 c then some e.2 else lookup rest c

/-- One piece of a table: the codes below `hi` that earlier chunks do not
    cover, and the certificates of those among them that need one. -/
structure Chunk where
  hi : Nat
  entries : List (Nat × Cert)

/-- Every row of the chunk that starts at code `lo` passes. -/
def Chunk.check {m n : Nat} [NeZero m] [NeZero n] (syms : List (Symmetry m n)) (lo : Nat)
    (ch : Chunk) : Bool :=
  allFrom (fun c => rowOK syms (lookup ch.entries c) c) lo (ch.hi - lo)

/-- The table a list of consecutive chunks stands for. -/
def certOf : List Chunk → Nat → Option Cert
  | [], _ => none
  | ch :: rest, c => bif Nat.blt c ch.hi then lookup ch.entries c else certOf rest c

/-- Every chunk of a list that starts at code `lo` passes its check. -/
def Covered {m n : Nat} [NeZero m] [NeZero n] (syms : List (Symmetry m n)) :
    Nat → List Chunk → Prop
  | _, [] => True
  | lo, ch :: rest => ch.check syms lo = true ∧ Covered syms ch.hi rest

theorem Covered.nil {m n : Nat} [NeZero m] [NeZero n] {syms : List (Symmetry m n)} {lo : Nat} :
    Covered syms lo [] :=
  trivial

theorem Covered.cons {m n : Nat} [NeZero m] [NeZero n] {syms : List (Symmetry m n)} {lo : Nat}
    {ch : Chunk} {rest : List Chunk} (h : ch.check syms lo = true)
    (hrest : Covered syms ch.hi rest) : Covered syms lo (ch :: rest) :=
  ⟨h, hrest⟩

/-- Where a list of chunks that starts at code `lo` ends. -/
def upTo : Nat → List Chunk → Nat
  | lo, [] => lo
  | _, ch :: rest => upTo ch.hi rest

theorem rows_of_covered {m n : Nat} [NeZero m] [NeZero n] (syms : List (Symmetry m n)) :
    ∀ (chunks : List Chunk) (lo : Nat), Covered syms lo chunks →
      ∀ c, lo ≤ c → c < upTo lo chunks → rowOK syms (certOf chunks c) c = true
  | [], lo, _, c, h1, h2 => absurd h2 (Nat.not_lt.mpr h1)
  | ch :: rest, lo, hcov, c, h1, h2 => by
    show rowOK syms (bif Nat.blt c ch.hi then lookup ch.entries c else certOf rest c) c = true
    cases hlt : Nat.blt c ch.hi with
    | true =>
      have hc : c < ch.hi := Nat.blt_eq.mp hlt
      exact allFrom_spec _ _ hcov.1 c h1 (by omega)
    | false =>
      have hc : ch.hi ≤ c := Nat.not_lt.mp fun h => by
        rw [Nat.blt_eq.mpr h] at hlt
        exact Bool.noConfusion hlt
      exact rows_of_covered syms rest ch.hi hcov.2 c hc h2

/-- Chunks that pass their checks and reach the last code of the class decide
    the class. -/
theorem decidedBy_of_covered {m n : Nat} [NeZero m] [NeZero n]
    (syms : List (Symmetry m n)) (chunks : List Chunk)
    (hcov : Covered syms 0 chunks) (hend : upTo 0 chunks = radix m n ^ (m * n)) :
    DecidedBy (decide syms (certOf chunks)) :=
  decidedBy_of_rows syms (certOf chunks) fun c hc =>
    rows_of_covered syms chunks 0 hcov c (Nat.zero_le c) (hend ▸ hc)

end Cell

end Utmost
