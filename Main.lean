import Beavers

open Beavers

def dominated (n m : Nat) : Bool :=
  m > 2^n || n ≥ m || (m ≥ 4 && n ≥ m-1)

def cell (n m : Nat) : String :=
  if dominated n m then "" else
  let lo := lower n m
  let hi := upper n m
  if lo == hi then toString lo else s!"{lo}–{hi}"

def table : IO Unit := do
  let vars := List.range' 1 6
  IO.println "| m/n | 1 | 2 | 3 | 4 | 5 | 6 |"
  IO.println "| ---: | ---: | ---: | ---: | ---: | ---: | ---: |"
  for m in [2:17] do
    let row := String.intercalate " | " (vars.map fun n => cell n m)
    IO.println s!"| {m} | {row} |"

def main (args : List String) : IO UInt32 := do
  if args == ["--table"] then
    table
    return 0
  let [some n, some m] := args.map String.toNat? | do
    IO.eprintln "Usage: lake exe bounds <variables> <clauses>  or  lake exe bounds --table"
    return 1
  let lo := lower n m
  let hi := upper n m
  if lo == hi then
    IO.println s!"B({n}, {m}) = {lo}"
  else
    IO.println s!"{lo} ≤ B({n}, {m}) ≤ {hi}"
  return 0
