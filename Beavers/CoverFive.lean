import Beavers.CoverData
import Beavers.CoverHull

/-! The 232 slots stand for the non-tautological clauses on five
variables of width at least two. -/
namespace Beavers.Small.Cover.Five

def slot (c : Nat) := slots >>> (8*c) &&& 255
def load (t i : Nat) := t >>> (232*i) &&& (2^232-1)
def code (i : Nat) := codes >>> (10*i) &&& 1023
def face (i : Nat) := faces >>> (32*i) &&& 4294967295

/-- An index hint for the lowest set bit. Exhaustiveness follows by
checking that all pending bits are cleared before the fuel runs out. -/
def first (mask : Nat) := index >>> (8 * ((mask ^^^ (mask &&& (mask-1))) % 269)) &&& 255

def hull (live : Nat) :=
  axis 5 live 0xAAAAAAAA 0 ||| axis 5 live 0xCCCCCCCC 1 ||| axis 5 live 0xF0F0F0F0 2 |||
    axis 5 live 0xFF00FF00 3 ||| axis 5 live 0xFFFF0000 4

def query (_ : List Nat) (live opts stream _ : Nat) : Nat × Nat :=
  let v := stream &&& 31
  if live.testBit v then (load through v &&& opts,stream >>> 5) else (0,0)

def certify (L : List Nat) (stream : Nat) :=
  if (testTree 5 10 4 L 0 stream 6).1 ≤ 10 then stream >>> 84 else 0

def grid : Grid := ⟨5,232,slot,code,face,load db,first,hull,query,certify⟩

end Beavers.Small.Cover.Five
