import Utmost.Typed

/-!
# The `Typed` test of the `(4, 2)` case tree, from Lean, for a list

Prints, for each machine of a file in standard format (one a line), a letter
for the right side and one for the left (the right side of the mirror image):
`m` if `Typed.find 64 32 4096` gives a table of `Margin` that passes the
check, `t` if it gives a typing that passes, `-` if what it gives does not
pass. The machine passes `Typed.family.test` when neither letter is `-`.
`examples/typed_flags.rs` prints the same two letters from the tests of
`examples/structure.rs`, so the two outputs can be compared with `diff`.
From `lean/`:

    lake env lean --run ../decidability/open4x2/TypedFlags.lean 4 2 FILE > lean.flags
    ../target/release/examples/typed_flags FILE > rust.flags
    diff lean.flags rust.flags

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
    out.putStrLn s!"{spec}\t{side M}{side M.reflect}"
