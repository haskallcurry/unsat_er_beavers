import Beavers.NineInput
import Beavers.Nine8
import Beavers.Nine9
import Beavers.Prefix

/-! A five-variable nine-clause formula requiring at least 13 ER steps. -/
namespace Beavers.Certificate.Nine

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16000 in
private theorem searched : Prefix.test 5 db9 samples9.length db8 samples8.length
    inputs (Prefix.allMoves 5 inputs) (2^samples9.length - 1) 4 := by decide +kernel

theorem lower : 13 ≤ B 5 9 :=
  Prefix.certify good9 good8 searched (by decide +kernel) (by decide +kernel)
    rfl (by decide) (by decide) (Or.inr ⟨by decide,gate⟩)

end Beavers.Certificate.Nine
