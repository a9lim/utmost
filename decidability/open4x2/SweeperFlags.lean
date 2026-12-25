import Utmost.Sweeper

/-!
# The `Sweep` test of section 23.3, from Lean, for a list

Prints, for each machine of a file in standard format (one a line), a letter
for the left side and a letter for the right, in the order of the tool, for
the search with the tool's period 12:

- `F`: the search of `Sweeper.sideS 12` closes without a block, and its
  table, as a table of `Margin`, passes `Typed.certB`;
- `S`: the search closes with a block, and its table passes
  `Sweeper.checkB`;
- `f`, `s`: the search closes and the table does not pass;
- `-`: the search does not close.

`examples/multipliers.rs` names the two sides of each machine with `--out`;
`Blank` and `Fin` are `F`, `Sweep` is `S`, anything else `-`. From `lean/`:

    lake env lean --run ../decidability/open4x2/SweeperFlags.lean 4 2 FILE > lean.flags
    ../target/release/examples/multipliers FILE --out sides.tsv
    awk -F'\t' 'function k(s){return (s=="Blank"||s=="Fin")?"F":(s=="Sweep")?"S":"-"}
      {print $1 "\t" k($2) k($3)}' sides.tsv > rust.flags
    cut -f1,2 lean.flags | diff - rust.flags

A third field is the verdict of the family, which tries the periods
`Sweeper.periods` in turn: the first period at which what the search gives
passes `Sweeper.certB`, or `-`. The machine passes `Sweeper.family.test`
when it is not `-`. With period 12 alone that is when the letters are `F`
and `S` in either order.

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

/-- The letter of the right side of `M`. The left side of a machine is the
    right side of its mirror image. -/
def letter {m n : Nat} [NeZero n] (M : TM m n) : Char :=
  match Sweeper.sideS 12 60000 M with
  | none => '-'
  | some (T, false) =>
    if Typed.certB M 72 60000 (.margin (Sweeper.toMargin T)) then 'F' else 'f'
  | some (T, true) => if Sweeper.checkB M 60000 T then 'S' else 's'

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
    let Mr : TM m n := freeze M.reflect
    let l := letter Mr
    let r := letter M
    let fam := Sweeper.periods.find? fun p =>
      match Sweeper.findAt p 60000 M with
      | some c => Sweeper.certB 72 60000 M c
      | none => false
    let v := match fam with
      | some p => toString p
      | none => "-"
    out.putStrLn s!"{spec}\t{l}{r}\t{v}"
