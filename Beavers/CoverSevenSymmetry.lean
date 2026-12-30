import Beavers.CoverNormalize
import Beavers.CoverSevenData

/-! Normalize both companions of the initial binary. -/
namespace Beavers.Small.Cover.Seven

private def prefixes : List Nat := [10272, 11296, 11808, 12064, 12192]

set_option maxHeartbeats 100000000
set_option maxRecDepth 36000

private theorem left : Normalize.LeftCheck 5 prefixes := by decide +kernel
private theorem both : Normalize.BothCheck 5 prefixes roots := by decide +kernel

theorem representative : Representatives 5 roots := Normalize.representative left both

theorem roots_info : ∀ R ∈ roots, R.length = 3 ∧ R.Nodup := by decide +kernel

end Beavers.Small.Cover.Seven
