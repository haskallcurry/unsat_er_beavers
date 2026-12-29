import Beavers.SevenTenMain
import Beavers.SevenTenExtra

namespace Beavers.Certificate.SevenTen
open Prefix

def inputs : List Nat := [10, 33, 644, 10304, 1296, 4176, 9220, 2432, 537, 4134]

def symmetries : List (List Nat) :=
  [[0, 2, 4, 6, 8, 10, 12],
   [1, 4, 2, 7, 13, 10, 9]]

noncomputable def backed := resume 7 db9 66
  (resume 7 db8 15 (fallback db7 4))

theorem backed_ok : Covers 7 9 backed :=
  resume_ok good9 (resume_ok good8 (fallback_ok (by decide) good7))

noncomputable def check (x : Nat) (moves : List Nat) :=
  testWith 7 db10 91 backed (x :: inputs) (newMoves 7 x inputs moves)
    (lookup db10 91 x) 4

set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

def tail0 : List Nat := [642, 4161, 1281, 9218, 536, 4132, 521, 4130, 6416, 10756, 1108, 1172, 4628, 2128, 2180, 657, 4166, 8528, 8580, 400, 8260, 10496, 2150, 2201, 1049, 1062, 5382, 9745]
theorem check0 : check 40 tail0 := by decide +kernel

def tail1 : List Nat := [4161, 1281, 9218, 536, 4132, 521, 4130, 6416, 10756, 1108, 1172, 4628, 2128, 2180, 657, 4166, 8528, 8580, 400, 8260, 10496, 2150, 2201, 1049, 1062, 5382, 9745]
theorem check1 : check 642 tail1 := by decide +kernel

def tail2 : List Nat := [1281, 536, 4132, 521, 4130, 6416, 10756, 1108, 1172, 4628, 2128, 2180, 657, 4166, 8528, 8580, 400, 8260, 10496, 2150, 2201, 1049, 1062, 5382, 9745]
theorem check2 : check 9218 tail2 := by decide +kernel

def tail3 : List Nat := [4132, 521, 4130, 6416, 10756, 1108, 1172, 4628, 2128, 2180, 657, 4166, 8528, 8580, 400, 8260, 10496, 2150, 2201, 1049, 1062, 5382, 9745]
theorem check3 : check 536 tail3 := by decide +kernel

def tail4 : List Nat := [521, 6416, 10756, 1108, 1172, 4628, 2128, 2180, 657, 4166, 8528, 8580, 400, 8260, 10496, 2150, 2201, 1049, 1062, 5382, 9745]
theorem check4 : check 4130 tail4 := by decide +kernel

def tail5 : List Nat := [6416, 1108, 1172, 4628, 2128, 2180, 657, 4166, 8528, 8580, 400, 8260, 10496, 2150, 2201, 1049, 1062, 5382, 9745]
theorem check5 : check 10756 tail5 := by decide +kernel

def tail6 : List Nat := [1108, 4628, 2128, 2180, 657, 4166, 8528, 8580, 400, 8260, 10496, 2150, 2201, 1049, 1062, 5382, 9745]
theorem check6 : check 1172 tail6 := by decide +kernel

def tail7 : List Nat := [2128, 2180, 657, 4166, 8528, 8580, 400, 8260, 10496, 2150, 2201, 1049, 1062, 5382, 9745]
theorem check7 : check 4628 tail7 := by decide +kernel

def tail8 : List Nat := [2128, 657, 4166, 8528, 8580, 400, 8260, 10496, 2150, 2201, 1049, 1062, 5382, 9745]
theorem check8 : check 2180 tail8 := by decide +kernel

def tail9 : List Nat := [4166, 8528, 8580, 400, 8260, 10496, 2150, 2201, 1049, 1062, 5382, 9745]
theorem check9 : check 657 tail9 := by decide +kernel

def tail10 : List Nat := [8580, 400, 8260, 10496, 2150, 2201, 1049, 1062, 5382, 9745]
theorem check10 : check 8528 tail10 := by decide +kernel

def tail11 : List Nat := [400, 10496, 2150, 2201, 1049, 1062, 5382, 9745]
theorem check11 : check 8260 tail11 := by decide +kernel

def tail12 : List Nat := [2150, 2201, 1049, 1062, 5382, 9745]
theorem check12 : check 10496 tail12 := by decide +kernel

def tail13 : List Nat := [2201, 1049, 1062, 5382, 9745]
theorem check13 : check 2150 tail13 := by decide +kernel

def tail14 : List Nat := [1062, 5382, 9745]
theorem check14 : check 1049 tail14 := by decide +kernel

def tail15 : List Nat := [9745]
theorem check15 : check 5382 tail15 := by decide +kernel

end Beavers.Certificate.SevenTen
