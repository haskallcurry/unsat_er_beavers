import Beavers.SixNineData

/-! A six-variable nine-clause formula requiring at least 13 ER steps. -/
namespace Beavers.Certificate.SixNine

def inputs : List Nat := [2304, 552, 642, 133, 25, 2624, 1312, 1042, 1092]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16000 in
private theorem searched : Prefix.test 6 db9 samples9.length db8 samples8.length
    inputs (Prefix.allMoves 6 inputs) (2^samples9.length - 1) 4 := by decide +kernel

theorem lower : 13 ≤ B 6 9 :=
  Prefix.certify good9 good8 searched (by decide +kernel) (by decide +kernel)
    rfl (by decide) (by decide) (by decide)

end Beavers.Certificate.SixNine
