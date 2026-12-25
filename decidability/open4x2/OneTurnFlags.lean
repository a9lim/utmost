import Utmost.OneTurn

/-!
# The tests of `Utmost.OneTurn`, from Lean, for a list

Prints, for each two-symbol machine of a file in standard format (one a line,
first tab-separated field), two letters `0`/`1`: the test of `OneTurn.family`
(`oneB M || oneB M.reflect`), and the test of the shape that file has an
argument of its own for (`leftB M || leftB M.reflect`), run by the Lean
interpreter. `examples/oneturn_flags.rs` prints the same two letters second
and third of its four, from tests written again in Rust, so the two can be
compared. From `lean/`:

    ../target/release/examples/oneturn_flags --all 3 2 > all32.txt
    lake env lean --run ../decidability/open4x2/OneTurnFlags.lean 3 all32.txt > lean.txt
    cut -c1-21,23-24 all32.txt | diff - lean.txt

The `cut` keeps the machine, the tab and the two letters: a `(3, 2)` machine
is 20 characters long, and a `(4, 2)` machine 27, so there it is
`cut -c1-28,30-31`.

Run on 2026-12-25, no difference in either letter:

| list | machines | tool's `OneTurn` | family test | loop on `1` |
|---|---:|---:|---:|---:|
| every orbit of `(3, 2)` | 403,361 | 101,050 | 92,588 | 8,477 |
| random `(4, 2)` tables, seed 7 | 200,000 | 48,002 | 45,036 | 2,949 |
| the `(4, 2)` orbits the case tree gives to `OneTurn` | 35,107 | 35,107 | 11,185 | 11,185 |

The family test fails on a machine of the tool's `OneTurn` exactly when its
single instruction in one direction is a loop reading `0` and writing `1`
(and the other direction does not pass).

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
  let text ← IO.FS.readFile args[1]!
  let out ← IO.getStdout
  for line in text.splitOn "\n" do
    let spec := (line.splitOn "\t")[0]!
    if spec.length = 0 then continue
    let M : TM m 2 := freeze (parseTM m 2 spec)
    out.putStrLn s!"{spec}\t{b (OneTurn.family.test M)}{b (OneTurn.leftB M || OneTurn.leftB M.reflect)}"
