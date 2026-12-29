import Beavers.CoverMasks
import Beavers.CoverChange

/-! A five-variable search restricted to clauses of width three.
The high bit of a query selects a face whose remaining private
vertices no longer span it. The other queries select an open vertex. -/
namespace Beavers.Small.Cover.Ternary
open Five (slot code face load db first hull through)

def combine (n x y : Nat) := x + (y <<< n)

def ternary : Nat := (2^80 - 1) <<< 40

def clipped (L : List Nat) (s : Nat) :=
  match L[s &&& 31]? with
  | none => (0,0)
  | some c =>
    let privateMask := face (slot c) &&& Five.grid.uncovered (L.erase c)
    if hull privateMask == c then (0,0) else (0,s >>> 6)

def query (L : List Nat) (live opts s _ : Nat) :=
  if s.testBit 5 then clipped L s else
  let v := s &&& 31
  if live.testBit v then (load through v &&& opts,s >>> 6) else (0,0)

def certify (L : List Nat) (stream : Nat) :=
  if (testTree 5 15 4 L 0 stream 6).1 ≤ 15 then stream >>> 124 else 0

def grid : Grid := ⟨5,232,slot,code,face,load db,first,hull,query,certify⟩

end Beavers.Small.Cover.Ternary
