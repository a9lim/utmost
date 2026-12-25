import Utmost.OneTurn

/-!
# The tests of `Utmost.OneTurn`, from Lean, for a list

Prints, for each two-symbol machine of a file in standard format (one a line,
first tab-separated field), three letters `0`/`1`: the test of
`OneTurn.family` (`oneB M || oneB M.reflect`), and the tests of the two
shapes with an argument of their own, the loop on `1`
(`leftB M || leftB M.reflect`) and the loop on `0` whose turn halts or writes
`1` (`turnB M || turnB M.reflect`), run by the Lean interpreter.
`examples/oneturn_flags.rs` prints the same three letters second, third and
fourth of its five, from tests written again in Rust, so the two can be
compared. From `lean/`:

    ../target/release/examples/oneturn_flags --all 3 2 > all32.txt
    lake env lean --run ../decidability/open4x2/OneTurnFlags.lean 3 all32.txt > lean.txt
    cut -c1-21,23-25 all32.txt | diff - lean.txt

The `cut` keeps the machine, the tab and the three letters: a `(3, 2)`
machine is 20 characters long, and a `(4, 2)` machine 27, so there it is
`cut -c1-28,30-32`.

Run on 2026-12-25, no difference in any letter:

| list | machines | tool's `OneTurn` | family test | loop on `1` | loop on `0` |
|---|---:|---:|---:|---:|---:|
| every orbit of `(3, 2)` | 403,361 | 101,050 | 97,426 | 8,477 | 4,851 |
| random `(4, 2)` tables, seed 7 | 200,000 | 48,002 | 46,605 | 2,949 | 1,569 |
| the `(4, 2)` orbits the case tree gives to `OneTurn` | 35,107 | 35,107 | 23,146 | 11,185 | 11,961 |
| the 370 of them that seventeen routes left | 370 | 370 | 264 | 0 | 264 |

The family test fails on a machine of the tool's `OneTurn` exactly when its
single instruction in one direction is a loop reading `0` and writing `1`
whose state writes `0` on a `1` (and the other direction does not pass).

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
    out.putStrLn s!"{spec}\t{b (OneTurn.family.test M)}{b (OneTurn.leftB M || OneTurn.leftB M.reflect)}{b (OneTurn.turnB M || OneTurn.turnB M.reflect)}"
