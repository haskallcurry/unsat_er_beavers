import Beavers.SixTenMain

/- The search checks each orbit of first moves. -/
namespace Beavers.Certificate.SixTen
open Prefix

def inputs : List Nat := [10, 160, 529, 2068, 324, 1089, 2656, 1424, 2313, 1542]

def symmetries : List (List Nat) :=
  [[0, 2, 4, 6, 8, 10],
   [2, 0, 6, 4, 9, 11],
   [4, 6, 0, 2, 8, 11],
   [6, 4, 2, 0, 9, 10],
   [2, 0, 4, 6, 10, 8],
   [0, 2, 6, 4, 11, 9],
   [6, 4, 0, 2, 11, 8],
   [4, 6, 2, 0, 10, 9]]

def backed := fun (_ _ : List Nat) => false

theorem backed_ok : Covers 6 9 backed := by
  intro L moves _ _ _ fail
  contradiction

def check (x : Nat) (moves : List Nat) :=
  testWith 6 db10 samples10.length backed (x :: inputs) (newMoves 6 x inputs moves)
    (lookup db10 samples10.length x) 4

set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

def tail0 : List Nat := [292, 322, 641, 1057, 1096, 2066, 2180, 1408, 1538, 2312, 2592, 85, 1297, 1300, 1556, 1604, 2321, 2369, 2625, 2628, 329, 404, 534, 609, 1094, 1169, 2073, 2148, 409, 614, 1174, 2153]
theorem check0 : check 536 tail0 := by decide +kernel

def tail1 : List Nat := [1408, 1538, 2592, 85, 1297, 1300, 1556, 1604, 2321, 2369, 2625, 2628, 329, 404, 534, 609, 1094, 1169, 2073, 2148, 409, 614, 1174, 2153]
theorem check1 : check 2312 tail1 := by decide +kernel

def tail2 : List Nat := [1297, 1300, 1556, 1604, 2321, 2369, 2625, 2628, 329, 404, 534, 609, 1094, 1169, 2073, 2148, 409, 614, 1174, 2153]
theorem check2 : check 85 tail2 := by decide +kernel

def tail3 : List Nat := [1297, 1300, 1556, 1604, 2321, 2369, 2628, 329, 404, 534, 609, 1094, 1169, 2073, 2148, 409, 614, 1174, 2153]
theorem check3 : check 2625 tail3 := by decide +kernel

def tail4 : List Nat := [329, 404, 534, 609, 1094, 2073, 2148, 409, 614, 1174, 2153]
theorem check4 : check 1169 tail4 := by decide +kernel

def tail5 : List Nat := [409, 614, 1174]
theorem check5 : check 2153 tail5 := by decide +kernel

end Beavers.Certificate.SixTen
