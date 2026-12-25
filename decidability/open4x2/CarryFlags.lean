import Utmost.Carry

/-!
# The `Carry` test of the `(4, 2)` case tree, from Lean, for a list

Prints, for each machine of a file in standard format (one a line), four
fields after it:

1. a letter for the right side and one for the left, as `TypedFlags.lean`
   does: `m` if `Typed.find 64 32 4096` gives a table of `Margin` that passes
   the check, `t` if it gives a typing that passes, `-` otherwise;
2. six letters, `c` or `-`: `Carry.openB` of the machine with blocks of one,
   two and three cells, which is that the tables `Carry.findC` gives for
   its right side are closed and their chains of ways repeat, then of the
   mirror image with the same, which is the left side;
3. `1` or `0`: `Carry.test`, with single cells;
4. `1` or `0`: `Carry.testB`, with blocks of one, two or three cells.

`examples/carry_flags.rs` prints the same four fields from the tests of
`examples/structure.rs`. From `lean/`:

    lake env lean --run ../decidability/open4x2/CarryFlags.lean 4 2 FILE > lean.flags
    ../target/release/examples/carry_flags FILE > rust.flags
    diff lean.flags rust.flags

Run that way it is interpreted and takes about 50 ms a machine. For the long
lists it was compiled: `lean -c` on a copy of this file under `lean/`, then
`leanc` with the objects that `lake build cores` leaves in
`.lake/build/ir`, which gives about 5 ms a machine.

Nothing here is part of a proof.
-/

open Utmost

/-- Parse the standard text format into a table, for running tests only. -/
def parseTM (m n : Nat) (spec : String) : TM m n :=
  let rows := (spec.splitOn "_").toArray
  { trans := fun q s =>
      let row := (rows.getD q.val "").toList.toArray
      let c0 := row.getD (3 * s.val) '-'
      let c1 := row.getD (3 * s.val + 1) '-'
      let c2 := row.getD (3 * s.val + 2) '-'
      if c0 = '-' || c2 = 'Z' then .halt
      else
        let w := c0.toNat - '0'.toNat
        let p := c2.toNat - 'A'.toNat
        if hw : w < n then
          if hp : p < m then .step ⟨w, hw⟩ (if c1 = 'L' then .L else .R) ⟨p, hp⟩ else .halt
        else .halt }

/-- Freeze the table into arrays so repeated lookups are cheap. -/
def freeze {m n : Nat} (M : TM m n) : TM m n :=
  let tbl := (Array.finRange m).map fun q => (Array.finRange n).map fun s => M.trans q s
  { trans := fun q s => (tbl.getD q.val #[]).getD s.val .halt }

def side {m n : Nat} [NeZero n] (M : TM m n) : Char :=
  let c := Typed.find 64 32 4096 M
  if Typed.certB M 32 4096 c then
    match c with
    | .margin _ => 'm'
    | .typed _ _ => 't'
  else '-'

def carrySide {m n : Nat} [NeZero n] (M : TM m n) : String :=
  String.ofList ([0, 1, 2].map fun j => if Carry.openB j M then 'c' else '-')

def main (args : List String) : IO Unit := do
  let m := args[0]!.toNat!
  let n := args[1]!.toNat!
  let text ← IO.FS.readFile args[2]!
  let out ← IO.getStdout
  for line in text.splitOn "\n" do
    let spec := (line.splitOn "\t")[0]!
    if spec.length = 0 then continue
    if hn : n = 0 then continue else
    have : NeZero n := ⟨hn⟩
    let M : TM m n := freeze (parseTM m n spec)
    let R : TM m n := freeze M.reflect
    let t := if Carry.test M then 1 else 0
    let tb := if Carry.testB M then 1 else 0
    out.putStrLn s!"{spec}\t{side M}{side R}\t{carrySide M}{carrySide R}\t{t}\t{tb}"
