import Beavers.CoverNormalize
import Beavers.CoverSixData

/-! Normalize both companions of the initial binary. -/
namespace Beavers.Small.Cover.Six

private def prefixes : List Nat := [2576, 2832, 2960, 3024]

set_option maxHeartbeats 100000000
set_option maxRecDepth 36000

private theorem left : Normalize.LeftCheck 4 prefixes := by decide +kernel
private theorem both : Normalize.BothCheck 4 prefixes roots := by decide +kernel

theorem representative : Representatives 4 roots := Normalize.representative left both

theorem roots_info : ∀ R ∈ roots, R.length = 3 ∧ R.Nodup := by decide +kernel

end Beavers.Small.Cover.Six
