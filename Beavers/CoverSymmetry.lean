import Beavers.CoverNormalize
import Beavers.CoverCases

/-! Normalize both companions of the initial binary. -/
namespace Beavers.Small.Cover.Five

private def prefixes : List Nat := [648, 712, 744]

set_option maxHeartbeats 100000000
set_option maxRecDepth 36000

private theorem left : Normalize.LeftCheck 3 prefixes := by decide +kernel
private theorem both : Normalize.BothCheck 3 prefixes roots := by decide +kernel

theorem representative : Representatives 3 roots := Normalize.representative left both

theorem roots_info : ∀ R ∈ roots, R.length = 3 ∧ R.Nodup := by decide +kernel

end Beavers.Small.Cover.Five
