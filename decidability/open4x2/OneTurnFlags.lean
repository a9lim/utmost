import Utmost.OneTurn

/-!
# The test of `Utmost.OneTurn.family`, from Lean, for a list

Prints, for each two-symbol machine of a file in standard format (one a line,
first tab-separated field), one letter `0`/`1`: the test of `OneTurn.family`,
run by the Lean interpreter. `examples/oneturn_flags.rs` prints the same
letter second of its three, from a test written again in Rust, so the two can
be compared. From `lean/`:

    ../target/release/examples/oneturn_flags --all 3 2 > all32.txt
    lake env lean --run ../decidability/open4x2/OneTurnFlags.lean 3 all32.txt > lean.txt
    cut -c1-21,23 all32.txt | diff - lean.txt

The `cut` keeps the machine, the tab and the second letter: a `(3, 2)`
machine is 20 characters long, and a `(4, 2)` machine 27, so there it is
`cut -c1-28,30`.

Run on 2026-12-25: no difference on the 403,361 orbits of `(3, 2)`, on a
random sample of 200,000 `(4, 2)` tables (seed 7), or on the 35,107 orbits of
`(4, 2)` that the case tree gives to `OneTurn`, of which the test passes on
11,185.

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
    out.putStrLn s!"{spec}\t{b (OneTurn.family.test M)}"
