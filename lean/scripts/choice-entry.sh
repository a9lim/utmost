#!/bin/sh
# Where Classical.choice enters a constant's proof.
#
#   cd lean && scripts/choice-entry.sh Module.To.Import Constant.Name
#
# Prints the constants of the `Utmost` and `Decidability` namespaces that
# depend on `Classical.choice` while none of their direct dependencies in those
# namespaces do, each with the outside constants that bring it in. Typical
# culprits: `Exists.choose` (omega picks an atom out of an `∃` hypothesis in
# context; destructure or clear it first), `Classical.propDecidable` (`by_cases`
# or `if` on a Prop with no `Decidable` instance in scope), and
# `Classical.byContradiction` (omega or `by_contra` on a goal that is not
# arithmetic; `exfalso` first). Auxiliary names (`._proof_N`) belong to the
# theorem before them. Needs the module built (`lake build Module.To.Import`).
set -e
[ $# -eq 2 ] || { echo "usage: $0 Module.To.Import Constant.Name" >&2; exit 2; }
tmp=$(mktemp -t choice-entry).lean
trap 'rm -f "$tmp"' EXIT
{
  echo "import Lean"
  echo "import $1"
  sed -n '/^-- BEGIN/,$p' "$0" | sed 1d
  echo "#choiceEntry $2"
} > "$tmp"
lake env lean "$tmp" 2>&1 | grep -v '^  •'
exit 0
-- BEGIN
open Lean Elab Command

def directDeps (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some ci =>
    let a := ci.type.getUsedConstants
    match ci with
      | .thmInfo v => a ++ v.value.getUsedConstants
      | .defnInfo v => a ++ v.value.getUsedConstants
      | .opaqueInfo v => a ++ v.value.getUsedConstants
      | _ => a
  | none => #[]

/-- Every constant reachable from `root`, with whether it reaches choice. -/
partial def choiceMap (env : Environment) (root : Name) : Std.HashMap Name Bool := Id.run do
  -- iterative post-order DFS
  let mut memo : Std.HashMap Name Bool := {}
  let mut stack : Array (Name × Bool) := #[(root, false)]
  while h : stack.size > 0 do
    let (n, expanded) := stack[stack.size - 1]
    stack := stack.pop
    if memo.contains n && !expanded then continue
    if n == ``Classical.choice then memo := memo.insert n true; continue
    let ds := directDeps env n
    if expanded then
      let r := ds.any fun d => memo.getD d false
      memo := memo.insert n r
    else
      memo := memo.insert n false
      stack := stack.push (n, true)
      for d in ds do
        if !memo.contains d then stack := stack.push (d, false)
  return memo

elab "#choiceEntry " id:ident : command => do
  let env ← getEnv
  let memo := choiceMap env id.getId
  let ours (n : Name) : Bool := (`Utmost).isPrefixOf n || (`Decidability).isPrefixOf n
  let mut seen : NameSet := {}
  let mut work : Array Name := #[id.getId]
  let mut lines : Array String := #[]
  while h : work.size > 0 do
    let n := work[work.size - 1]
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    let ds := directDeps env n
    let ourBad := ds.filter fun d => ours d && memo.getD d false
    if ourBad.isEmpty then
      let ext := ds.filter fun d => !ours d && memo.getD d false
      lines := lines.push s!"{n}  <-  {ext.toList.take 8}"
    else
      work := work ++ ourBad
  logInfo (String.intercalate "\n" lines.toList)
