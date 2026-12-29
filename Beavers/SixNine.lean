import Beavers.SixNineData
import Beavers.PairCertificate

/-! A six-variable nine-clause formula requiring at least 13 ER steps. -/
namespace Beavers.Certificate.SixNine

def inputs : List Nat := [2304, 552, 642, 133, 25, 2624, 1312, 1042, 1092]

def points : List (Nat × Nat) :=
  [(1621,1625), (1366,2453), (1381,2393), (2666,2666), (2726,2726),
   (1450,1450), (2710,2710), (2469,2661), (2730,2730)]

theorem gate : GateWeight (inputs.map (decode 6)) 9 :=
  gate_of_pairs (points := points) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16000 in
private theorem searched : Prefix.test 6 db9 samples9.length db8 samples8.length
    inputs (Prefix.allMoves 6 inputs) (2^samples9.length - 1) 4 := by decide +kernel

theorem lower : 13 ≤ B 6 9 :=
  Prefix.certify good9 good8 searched (by decide +kernel) (by decide +kernel)
    rfl (by decide) (by decide) (Or.inr ⟨by decide,gate⟩)

end Beavers.Certificate.SixNine
