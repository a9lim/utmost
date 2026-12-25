import Decidability.M3N2.Families

/-!
# Which family accepts a machine

`lake exe routes 3 2 < machines` reads one machine a line in standard format
(the first field of a tab-separated line) and, for each machine that some
family of the class accepts, prints the machine, the position and the name of
the first such family in the class's list, and the cost of its test. The
tests are the Lean tests themselves, compiled, so no second implementation of
a family has to agree with them. Nothing here is part of a proof.
-/

open Utmost

/-- The machine a string in standard format names. -/
def ofSpec (m n : Nat) [NeZero m] [NeZero n] (s : String) : TM m n :=
  let cs := s.toList.toArray
  let tbl : Array (Action m n) := Id.run do
    let mut out := #[]
    for q in [0:m] do
      for x in [0:n] do
        let o := q * (3 * n + 1) + 3 * x
        let w := cs.getD o '-'
        let d := cs.getD (o + 1) '-'
        let p := cs.getD (o + 2) '-'
        if w == '-' || p == 'Z' then
          out := out.push .halt
        else
          out := out.push (.step (Fin.ofNat n (w.toNat - 48)) (if d == 'L' then .L else .R)
            (Fin.ofNat m (p.toNat - 65)))
    return out
  { trans := fun q x => tbl.getD (q.val * n + x.val) .halt }

partial def loop (h : IO.FS.Stream) (tests : List (String × Nat × (String → Bool))) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let spec := ((line.splitOn "\t").headD "").trimAscii.toString
  if !spec.isEmpty && spec != "machine" && !spec.startsWith "#" then
    let mut i := 0
    for (name, cost, test) in tests do
      if test spec then
        IO.println s!"{spec}\t{i}\t{name}\t{cost}"
        break
      i := i + 1
  loop h tests

def main (args : List String) : IO Unit := do
  let stdin ← IO.getStdin
  match args with
  | ["3", "2"] =>
    loop stdin (Decidability.M3N2.named.map fun f =>
      (f.name, f.cost, fun s => f.family.test (ofSpec 3 2 s)))
  | _ => IO.eprintln "usage: routes 3 2 < machines"
