import Beavers.CoverSevenData
import Beavers.CoverIncidence
import Beavers.CoverPairs

/-! Seven variables give 128 vertices and 2172 clauses of width
at least two. A query starts with one byte. The first 156 codes are
direct requests and the next eight identify a clipped face. The rest
describe groups of requests with additive demands. -/
namespace Beavers.Small.Cover.Seven

def slot (c : Nat) := lookup c fun x => slots >>> (12*x) &&& 4095
def code (i : Nat) := codes >>> (14*i) &&& 16383
def signs (i : Nat) := literals >>> (2172*i) &&& (2^2172-1)

def face (i : Nat) := lookup (code i) fun x => points 7 half x 7
def through (v : Nat) := candidates 7 2172 signs v 7

def first (mask : Nat) := index >>> (12 * ((mask ^^^ (mask &&& (mask-1))) % 2213)) &&& 4095

def hull (live : Nat) :=
  axis 7 live (half 0) 0 ||| axis 7 live (half 1) 1 ||| axis 7 live (half 2) 2 |||
    axis 7 live (half 3) 3 ||| axis 7 live (half 4) 4 ||| axis 7 live (half 5) 5 |||
    axis 7 live (half 6) 6

def masks : Masks := ⟨7,2172,slot,code,face,first,hull,through,signs⟩

def read (s : Nat) := lookup (s &&& 255) fun a =>
  if a < 156 then Query.single a (s >>> 8)
  else if a < 164 then .clipped (a-156) (s >>> 8)
  else .group 8 ((a-164)/15) ((a-164)%15) (s >>> 8)

/-- A decision tree or up to two reusable lemmas followed by a tree.
At five bits per node, a 15-step tree and its tag fit into 160 bits.
The version with two intermediate lemmas fits into 200 bits. -/
def certify (L : List Nat) (s : Nat) :=
  if s &&& 3 == 0 then
    if (testTree 7 15 5 L 0 (s >>> 2) 8).1 ≤ 15 then s >>> 160 else 0
  else
    let x := s >>> 2 &&& 16383
    let y := s >>> 16 &&& 16383
    let t := if s &&& 3 == 1 then chain 7 15 8 L (s >>> 16) [x]
             else chain 7 15 8 L (s >>> 30) [x,y]
    if t ≤ 15 then s >>> 200 else 0

def grid := masks.grid (fun i => lookup (code i) masks.allowed) read certify

end Beavers.Small.Cover.Seven
