import Beavers.FiveTenMain
import Beavers.FiveTenExtra

namespace Beavers.Certificate.FiveTen
open Prefix

def inputs : List Nat := [672, 538, 137, 148, 104, 70, 577, 386, 293, 336]

def symmetries : List (List Nat) :=
  [[0, 2, 4, 6, 8],
   [1, 3, 5, 7, 9],
   [4, 3, 0, 6, 9],
   [5, 2, 1, 7, 8],
   [2, 0, 9, 7, 5],
   [3, 1, 8, 6, 4],
   [8, 0, 3, 6, 5],
   [9, 1, 2, 7, 4],
   [0, 8, 4, 7, 2],
   [1, 9, 5, 6, 3],
   [4, 9, 0, 7, 3],
   [5, 8, 1, 6, 2],
   [2, 5, 9, 6, 0],
   [3, 4, 8, 7, 1],
   [8, 5, 3, 7, 0],
   [9, 4, 2, 6, 1]]

noncomputable def backed := resume 5 db9 15
  (resume 5 db8 5 (fallback db7 2))

theorem backed_ok : Covers 5 9 backed :=
  resume_ok good9 (resume_ok good8 (fallback_ok (by decide) good7))

noncomputable def check (x : Nat) (moves : List Nat) :=
  testWith 5 db10 77 backed (x :: inputs) (newMoves 5 x inputs moves)
    (lookup db10 77 x) 4

set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

def tail0 : List Nat := [90, 101, 154, 165, 325, 353, 356, 389, 417, 420, 586, 594, 600, 658, 664, 81, 98, 145, 162, 328, 392, 580, 644, 22, 41, 262, 274, 276, 521, 545, 552, 281, 298, 533, 550]
theorem check0 : check 650 tail0 := by decide +kernel

def tail1 : List Nat := [81, 98, 145, 162, 328, 392, 580, 22, 41, 262, 274, 276, 521, 545, 552, 281, 298, 533, 550]
theorem check1 : check 644 tail1 := by decide +kernel

def tail2 : List Nat := [22, 41, 262, 274, 276, 521, 545, 281, 298, 533, 550]
theorem check2 : check 552 tail2 := by decide +kernel

def tail3 : List Nat := [281, 298, 533]
theorem check3 : check 550 tail3 := by decide +kernel

end Beavers.Certificate.FiveTen
