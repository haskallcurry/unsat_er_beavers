import Beavers.PrefixBatch
import Beavers.SixTenMain
import Beavers.SixTenExtra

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

noncomputable def backed := resume 6 db9 66
  (resume 6 db8 9 (fallback db7 0))

theorem backed_ok : Covers 6 9 backed :=
  resume_ok good9 (resume_ok good8 (fallback_ok (by decide) good7))

noncomputable def start (x : Nat) (moves : List Nat) : Job :=
  ⟨x :: inputs, newMoves 6 x inputs moves, lookup db10 112 x, 5⟩

noncomputable def work (x : Nat) (moves : List Nat) := batches 6 db10 112 (start x moves)
noncomputable def run := Job.run 6 db10 112 backed

def tail0 : List Nat := [292, 322, 641, 1057, 1096, 2066, 2180, 1408, 1538, 2312, 2592, 85, 1297, 1300, 1556, 1604, 2321, 2369, 2625, 2628, 329, 404, 534, 609, 1094, 1169, 2073, 2148, 409, 614, 1174, 2153]
noncomputable def jobs0 := work 536 tail0

def tail1 : List Nat := [1408, 1538, 2592, 85, 1297, 1300, 1556, 1604, 2321, 2369, 2625, 2628, 329, 404, 534, 609, 1094, 1169, 2073, 2148, 409, 614, 1174, 2153]
noncomputable def jobs1 := work 2312 tail1

def tail2 : List Nat := [1297, 1300, 1556, 1604, 2321, 2369, 2625, 2628, 329, 404, 534, 609, 1094, 1169, 2073, 2148, 409, 614, 1174, 2153]
noncomputable def jobs2 := work 85 tail2

def tail3 : List Nat := [1297, 1300, 1556, 1604, 2321, 2369, 2628, 329, 404, 534, 609, 1094, 1169, 2073, 2148, 409, 614, 1174, 2153]
noncomputable def jobs3 := work 2625 tail3

def tail4 : List Nat := [329, 404, 534, 609, 1094, 2073, 2148, 409, 614, 1174, 2153]
noncomputable def jobs4 := work 1169 tail4

def tail5 : List Nat := [409, 614, 1174]
noncomputable def jobs5 := work 2153 tail5

end Beavers.Certificate.SixTen
