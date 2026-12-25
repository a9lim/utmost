import Utmost.Sweep
import Utmost.TagUniversality

/-!
# A candidate universal Turing machine with 2 states and 17 symbols

**Not a proof.** This file fixes the machine, the intermediate model, the
translation and the encoder, and reduces the claim to two statements,
`MachineSpec` and `TransformSpec`. `witness` builds a `StandardUTMWitness
machine` from proofs of the two. `TransformSpec` is proved in
`Universality/M2N17Transform.lean`. `MachineSpec` is open: it was checked by
running (`universality/2x17.md`, sections 2 to 4) and has not met the kernel.
The module is not imported from `Universality.lean`.

The machine is Rogozhin's `(2,18)` machine (*Small universal Turing machines*,
TCS 168, 1996) with the symbol `b3` deleted and the entry `(q1, b2)` changed
to `b1→ L q2`. It has 33 instructions and halts at `(q1, c1←)`.

Without `b3` the machine no longer restores the far cell of a production's
terminator `b b`: each use toggles it between `b` and `b2`, and a count must
not cross a terminator that is in the state `b2` (*stale*). `Prog` is the
model of what the machine does under that condition: a program is a list of
*families*, a family is a list of cells closed by one terminator, and address
`u`, cell `i` of family `k`, puts out `c_i + 1, c_{i+1}, …` to the end of its
family and toggles the family's terminator. `compile` turns any 2-tag system
into a program on which no count ever crosses a stale terminator, except in
the top family, where it does no harm.
-/

namespace Utmost

namespace M2N17

open List (replicate)

/-- Standard-format TM (2, 17): `gLAgLA4RA1RA3LA7RA9RA5LA5RA8LA8LB2LBdRAeLAfRB---0RA_2LB0RB0RB4RB1LBaRA7RB6LB9RB6LB5RAdRBdRBcLBgRBgLAbLB` -/
def machine : Utmost.TM 2 17 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨16, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨16, by omega⟩ .L ⟨0, by omega⟩
  | 0, 2 => .step ⟨4, by omega⟩ .R ⟨0, by omega⟩
  | 0, 3 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 0, 4 => .step ⟨3, by omega⟩ .L ⟨0, by omega⟩
  | 0, 5 => .step ⟨7, by omega⟩ .R ⟨0, by omega⟩
  | 0, 6 => .step ⟨9, by omega⟩ .R ⟨0, by omega⟩
  | 0, 7 => .step ⟨5, by omega⟩ .L ⟨0, by omega⟩
  | 0, 8 => .step ⟨5, by omega⟩ .R ⟨0, by omega⟩
  | 0, 9 => .step ⟨8, by omega⟩ .L ⟨0, by omega⟩
  | 0, 10 => .step ⟨8, by omega⟩ .L ⟨1, by omega⟩
  | 0, 11 => .step ⟨2, by omega⟩ .L ⟨1, by omega⟩
  | 0, 12 => .step ⟨13, by omega⟩ .R ⟨0, by omega⟩
  | 0, 13 => .step ⟨14, by omega⟩ .L ⟨0, by omega⟩
  | 0, 14 => .step ⟨15, by omega⟩ .R ⟨1, by omega⟩
  | 0, 15 => .halt
  | 0, 16 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 1, 0 => .step ⟨2, by omega⟩ .L ⟨1, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 1, 2 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 1, 3 => .step ⟨4, by omega⟩ .R ⟨1, by omega⟩
  | 1, 4 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 5 => .step ⟨10, by omega⟩ .R ⟨0, by omega⟩
  | 1, 6 => .step ⟨7, by omega⟩ .R ⟨1, by omega⟩
  | 1, 7 => .step ⟨6, by omega⟩ .L ⟨1, by omega⟩
  | 1, 8 => .step ⟨9, by omega⟩ .R ⟨1, by omega⟩
  | 1, 9 => .step ⟨6, by omega⟩ .L ⟨1, by omega⟩
  | 1, 10 => .step ⟨5, by omega⟩ .R ⟨0, by omega⟩
  | 1, 11 => .step ⟨13, by omega⟩ .R ⟨1, by omega⟩
  | 1, 12 => .step ⟨13, by omega⟩ .R ⟨1, by omega⟩
  | 1, 13 => .step ⟨12, by omega⟩ .L ⟨1, by omega⟩
  | 1, 14 => .step ⟨16, by omega⟩ .R ⟨1, by omega⟩
  | 1, 15 => .step ⟨16, by omega⟩ .L ⟨0, by omega⟩
  | 1, 16 => .step ⟨11, by omega⟩ .L ⟨1, by omega⟩
  | _, _ => .halt

/-! ## Symbols and states -/

/-- `1` with a left arrow, the blank. -/
abbrev IL : Fin 17 := 0
/-- `1`. -/
abbrev I : Fin 17 := 1
/-- `1` with a right arrow. -/
abbrev IR : Fin 17 := 2
/-- `1₁` with a right arrow. -/
abbrev JR : Fin 17 := 3
/-- `1₁` with a left arrow. -/
abbrev JL : Fin 17 := 4
/-- `b`. -/
abbrev B : Fin 17 := 5
/-- `b` with a right arrow. -/
abbrev BR : Fin 17 := 6
/-- `b` with a left arrow. -/
abbrev BL : Fin 17 := 7
/-- `b₁` with a right arrow. -/
abbrev DR : Fin 17 := 8
/-- `b₁` with a left arrow. -/
abbrev DL : Fin 17 := 9
/-- `b₂`, the stale form of a terminator's far cell. -/
abbrev B2 : Fin 17 := 10
/-- `c`. -/
abbrev C : Fin 17 := 11
/-- `c` with a right arrow. -/
abbrev CR : Fin 17 := 12
/-- `c` with a left arrow. -/
abbrev CL : Fin 17 := 13
/-- `c₁` with a right arrow. -/
abbrev ER : Fin 17 := 14
/-- `c₁` with a left arrow; `(q1, EL)` is the halting entry. -/
abbrev EL : Fin 17 := 15
/-- `c₂`. -/
abbrev C2 : Fin 17 := 16

abbrev q1 : Fin 2 := 0
abbrev q2 : Fin 2 := 1

/-! ## Family programs -/

/-- A program: families of cells, the family nearest the word first. -/
abbrev Prog := List (List Nat)

/-- The family and cell of address `u`. Each family takes one address per
    cell and one more, between the two cells of its terminator, which is not
    an address of anything. -/
def locate : Prog → Nat → Option (Nat × Nat)
  | [], _ => none
  | f :: P, u =>
    if u < f.length then some (0, u)
    else if u = f.length then none
    else (locate P (u - f.length - 1)).map fun p => (p.1 + 1, p.2)

/-- The output of cell `i` of family `k`: the cell plus one, then the rest of
    the family. -/
def cellOut (P : Prog) (k i : Nat) : List Nat :=
  ((P.getD k []).getD i 0 + 1) :: (P.getD k []).drop (i + 1)

/-- The number of addresses below the halting ones. -/
def size (P : Prog) : Nat := (P.map fun f => f.length + 1).sum

/-- A word of addresses, and for each family whether its terminator is stale. -/
structure PState where
  word : List Nat
  stale : List Bool
deriving DecidableEq, Repr

def toggle : List Bool → Nat → List Bool
  | [], _ => []
  | b :: bs, 0 => (!b) :: bs
  | b :: bs, k + 1 => b :: toggle bs k

/-- One step: drop two addresses, append the output of the first, toggle its
    family. An address that is no cell halts. -/
def Prog.step (P : Prog) (s : PState) : PState :=
  match s.word with
  | u :: _ :: rest =>
    match locate P u with
    | some (k, i) => ⟨rest ++ cellOut P k i, toggle s.stale k⟩
    | none => s
  | _ => s

def Prog.isHalted (P : Prog) (s : PState) : Bool :=
  match s.word with
  | u :: _ :: _ => (locate P u).isNone
  | _ => true

/-- The condition under which the machine follows the program for one step:
    the word has two symbols; a cell is read only while every family below
    its own is fresh, and the cells it puts out after the first are positive;
    a halting address is beyond every cell and every terminator, and is read
    only while every family but the top one is fresh. -/
def Prog.legalAt (P : Prog) (s : PState) : Bool :=
  match s.word with
  | u :: _ :: _ =>
    match locate P u with
    | some (k, i) =>
      (s.stale.take k).all (· == false) && ((P.getD k []).drop (i + 1)).all (1 ≤ ·)
    | none => decide (size P ≤ u) && (s.stale.take (P.length - 1)).all (· == false)
  | _ => false

def Prog.init (P : Prog) (w : List Nat) : PState := ⟨w, replicate P.length false⟩

/-- Every step of the run is one the machine follows. -/
def Prog.Legal (P : Prog) (s : PState) : Prop := ∀ n, P.legalAt (iter P.step n s) = true

def Prog.Halts (P : Prog) (s : PState) : Prop := ∃ n, P.isHalted (iter P.step n s) = true

/-! ## The tape -/

/-- A word: each address `u` as `u` cells of `1` and a `c`. -/
def encNat (w : List Nat) : List (Fin 17) := w.flatMap fun u => replicate u I ++ [C]

/-- The cells of a family: cell `c` as `c + 1` cells of `1` and a `b`. -/
def famCells (f : List Nat) : List (Fin 17) := f.flatMap fun c => replicate (c + 1) I ++ [B]

/-- The program left of the word, nearest cell first: each family, the far
    cell of its terminator (`b`, or `b₂` when stale), and the wall. -/
def layout : Prog → List Bool → List (Fin 17)
  | [], _ => [EL, EL]
  | f :: P, st => famCells f ++ (if st.headD false then B2 else B) :: layout P st.tail

/-- The configuration at the start of a cycle, after `z` cells of filler. -/
def startCfg (P : Prog) (z : Nat) (s : PState) : Config 2 17 :=
  .running q1 (Tape.atR (replicate z IL ++ BL :: layout P s.stale) (encNat s.word))

/-- The tape for a program and a start word. -/
def encodeTape (P : Prog) (w : List Nat) : Tape 17 := Tape.atR (BL :: layout P []) (encNat w)

/-- **Open.** The machine halts on the tape of a program exactly when the
    program halts, on every run all of whose steps are legal. Checked by
    running (`universality/scripts/sim217n.py`, `nest217.py machine`). -/
def MachineSpec : Prop :=
  ∀ (P : Prog) (w : List Nat), P.Legal (P.init w) →
    (HaltsFrom machine q1 (encodeTape P w) ↔ P.Halts (P.init w))

/-! ## From 2-tag systems to programs -/

section Compile

variable {k : Nat} (S : TwoTag (Fin k))

/-- The production of the symbol numbered `i`, empty if it has none. -/
def prodAt (i : Nat) : List (Fin k) := if h : i < k then S.out ⟨i, h⟩ else []

/-- The first address of the family of symbol `i`. Addresses `0` to `7` are a
    dummy family, the family of `t` and the family of `w`. -/
def base : Nat → Nat
  | 0 => 8
  | i + 1 => base i + 3 * (prodAt S i).length + 5

/-- The inert symbol of the top family, `μ → μ μ`. -/
def mu : Nat := base S k
/-- Its neighbour, `ω → ω`. -/
def om : Nat := mu S + 1
/-- The halting address. -/
def haltAddr : Nat := mu S + 3
/-- `t → μ`. -/
def tAddr : Nat := 2
/-- `w → μ w t`; `w + 1 → (w + 1) t`. -/
def wAddr : Nat := 4

/-- The segment of a symbol: the two addresses of its family that are read,
    around one `μ`. -/
def seg (b : Fin k) : List Nat :=
  match S.prod b with
  | none => [haltAddr S, mu S, haltAddr S]
  | some p => [base S b.val, mu S, base S b.val + 3 * p.length + 2]

/-- The segments of the production of symbol `i`, then `ω μ`. -/
def famBody (i : Nat) : List Nat := (prodAt S i).flatMap (seg S) ++ [om S, mu S]

/-- The family of symbol `i`: `famBody`, then `w t`, with the first cell one
    less than the address it puts out. -/
def fam (i : Nat) : List Nat :=
  ((famBody S i).headD 0 - 1) :: ((famBody S i).tail ++ [wAddr, tAddr])

/-- The program of a 2-tag system. -/
def compile : Prog :=
  [[1], [mu S - 1], [mu S - 1, wAddr, tAddr]] ++ (List.range k).map (fam S) ++ [[mu S - 1, mu S]]

/-- The word of the program for a word of the system. -/
def encWord (w : List (Fin k)) : List Nat := w.flatMap (seg S)

end Compile

/-- On the program of a 2-tag system in normal form every step is legal, and
    the program halts exactly when the system does. Proved as `transformSpec`
    in `Universality/M2N17Transform.lean`. -/
def TransformSpec : Prop :=
  ∀ {k : Nat} (S : TwoTag (Fin k)) (w : List (Fin k)), S.Normal w →
    (compile S).Legal ((compile S).init (encWord S w)) ∧
    ((compile S).Halts ((compile S).init (encWord S w)) ↔ S.Halts w)

/-! ## The witness, given the two open statements -/

/-- The machine simulates every 2-tag system in normal form, from one start
    state, if `MachineSpec` and `TransformSpec` hold. -/
def tagWitness (hM : MachineSpec) (hT : TransformSpec) :
    UniformTwoTagUTMWitness machine fun _ S w => S.Normal w where
  startState := q1
  encodeTape S w := encodeTape (compile S) (encWord S w)
  correct S w h := (hM _ _ (hT S w h).1).trans (hT S w h).2

/-- A standard universal Turing machine with 2 states and 17 symbols, if
    `MachineSpec` and `TransformSpec` hold. -/
def witness (hM : MachineSpec) (hT : TransformSpec) : StandardUTMWitness machine :=
  ((tagWitness hM hT).toUniformOfNormal).toStandard

/-! ## A run of the model

Rogozhin's example, `a₀ → a₁ a₀ a₂`, `a₁ → a₀`, `a₂` halts, from `a₁ a₀ a₀`.
The literals are the ones `universality/scripts/nest217.py` computes. -/

namespace Example

def sys : TwoTag (Fin 3) where
  prod i := match i.val with
    | 0 => some [1, 0, 2]
    | 1 => some [0]
    | _ => none

example : compile sys =
    [[1], [34], [34, 4, 2], [21, 35, 27, 8, 35, 19, 38, 35, 38, 36, 35, 4, 2],
     [7, 35, 19, 36, 35, 4, 2], [35, 35, 4, 2], [34, 35]] := by decide

example : encWord sys [1, 0, 0] = [22, 35, 27, 8, 35, 19, 8, 35, 19] := by decide

/-- The program reads its halting address after 13 steps, all of them legal. -/
example : (compile sys).isHalted
    (iter (compile sys).step 13 ((compile sys).init (encWord sys [1, 0, 0]))) = true := by
  decide +kernel

example : (List.range 14).all (fun n => (compile sys).legalAt
    (iter (compile sys).step n ((compile sys).init (encWord sys [1, 0, 0])))) = true := by
  decide +kernel

/-- The machine itself on a program of two families: one cycle, whose count
    crosses a fresh terminator, then a halting address. The model takes one
    legal step and halts; the machine halts after exactly 566 steps. -/
example : Prog.legalAt [[2], [1, 1]] (Prog.init [[2], [1, 1]] [2, 0, 5, 5]) = true ∧
    Prog.step [[2], [1, 1]] (Prog.init [[2], [1, 1]] [2, 0, 5, 5]) = ⟨[5, 5, 2, 1], [false, true]⟩ ∧
    Prog.legalAt [[2], [1, 1]] ⟨[5, 5, 2, 1], [false, true]⟩ = true ∧
    Prog.isHalted [[2], [1, 1]] ⟨[5, 5, 2, 1], [false, true]⟩ = true := by
  decide

example : (run machine 565 (.running q1 (encodeTape [[2], [1, 1]] [2, 0, 5, 5]))).isHalted = false ∧
    (run machine 566 (.running q1 (encodeTape [[2], [1, 1]] [2, 0, 5, 5]))).isHalted = true := by
  decide +kernel

/-- One family, used once and so left stale, then the address inside its
    terminator: the machine still halts, after exactly 633 steps. -/
example : (run machine 632 (.running q1 (encodeTape [[1, 1]] [0, 1]))).isHalted = false ∧
    (run machine 633 (.running q1 (encodeTape [[1, 1]] [0, 1]))).isHalted = true := by
  decide +kernel

end Example

end M2N17

end Utmost
