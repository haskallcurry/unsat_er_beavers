import Beavers.CoverTree
import Beavers.CoverSixData
import Beavers.CoverHull

/-! The search space for six variables. Clauses of width at least
two occupy 716 slots. The 64 vertices and the twelve literals each
give a set of slots. -/
namespace Beavers.Small.Cover.Six

def slot (c : Nat) := slots >>> (10*c) &&& 1023
def load (t i : Nat) := t >>> (716*i) &&& (2^716-1)
def code (i : Nat) := codes >>> (12*i) &&& 4095
def face (i : Nat) := faces >>> (64*i) &&& 0xFFFFFFFFFFFFFFFF
def first (mask : Nat) := index >>> (10 * ((mask ^^^ (mask &&& (mask-1))) % 757)) &&& 1023

def hull (live : Nat) :=
  axis 6 live 0xAAAAAAAAAAAAAAAA 0 ||| axis 6 live 0xCCCCCCCCCCCCCCCC 1 |||
    axis 6 live 0xF0F0F0F0F0F0F0F0 2 ||| axis 6 live 0xFF00FF00FF00FF00 3 |||
    axis 6 live 0xFFFF0000FFFF0000 4 ||| axis 6 live 0xFFFFFFFF00000000 5

/-- At each completed cover, verify a tree or a sequence of three
trees. The last two trees in the sequence may reuse earlier results.
There are at most 2*13+1 tree nodes, or 2*13+3 for the sequence. -/
def certify (L : List Nat) (s : Nat) :=
  if s.testBit 0 then
    let x := s >>> 1 &&& 4095
    let y := s >>> 13 &&& 4095
    if chain 6 13 7 L (s >>> 25) [x,y] ≤ 13 then s >>> 170 else 0
  else
    if (testTree 6 13 4 L 0 (s >>> 1) 7).1 ≤ 13 then s >>> 109 else 0

end Beavers.Small.Cover.Six
