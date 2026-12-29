import Beavers

open Beavers

def cell (n m : Nat) : String :=
  if !feasible n m then "" else
  let lo := lower n m
  let hi := upper n m
  if lo == hi then toString lo else s!"{lo}–{hi}"

def table : IO Unit := do
  let vars := List.range' 1 Small.tableVariables
  IO.println s!"| m/n | {String.intercalate " | " (vars.map toString)} |"
  IO.println s!"| {String.intercalate " | " (List.replicate (vars.length+1) "---:")} |"
  for m in [2:Small.tableClauses+1] do
    let row := String.intercalate " | " (vars.map fun n => cell n m)
    IO.println s!"| {m} | {row} |"

def main (args : List String) : IO UInt32 := do
  if args == ["--table"] then
    table
    return 0
  let [some n, some m] := args.map String.toNat? | do
    IO.eprintln "Usage: lake exe bounds <variables> <clauses>  or  lake exe bounds --table"
    return 1
  if !feasible n m then
    IO.println s!"No minimally UNSAT CNF exists for n = {n}, m = {m}."
    return 0
  let lo := lower n m
  let hi := upper n m
  if lo == hi then
    IO.println s!"B({n}, {m}) = {lo}"
  else
    IO.println s!"{lo} ≤ B({n}, {m}) ≤ {hi}"
  return 0
