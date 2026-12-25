import Utmost.Margin

/-!
# The `Margin` test of the `(4, 2)` case tree, from Lean, for a list

Prints, for each machine of a file in standard format (one a line), two
letters `0`/`1`: `Margin.sideB 64 32 4096` on the machine and on its mirror
image, that is, whether the search for a closed set of margin words succeeds
and its table passes the check, on the right and on the left. The machine
passes `Margin.family.test` when both do. `examples/margin_flags.rs` prints
the same two letters from the test of `examples/structure.rs`, so the two
outputs can be compared with `diff`. From `lean/`:

    lake env lean --run ../decidability/open4x2/MarginFlags.lean 4 2 FILE > lean.flags
    ../target/release/examples/margin_flags FILE > rust.flags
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

def b (x : Bool) : Char := if x then '1' else '0'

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
    out.putStrLn s!"{spec}\t{b (Margin.sideB 64 32 4096 M)}{b (Margin.sideB 64 32 4096 M.reflect)}"
