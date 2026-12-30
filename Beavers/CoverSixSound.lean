import Beavers.CoverSixMasks
import Beavers.CoverSixQuery
import Beavers.CoverDemandSound

/-! Instantiate the common demand checker for the six-dimensional cube. -/
namespace Beavers.Small.Cover.Six

theorem checked_masks : masks.Checked :=
  ⟨by decide,index_ok,fun _ => Nat.lt_of_le_of_lt Nat.and_le_right (by decide),
    hit_iff,hull_eq,in_through,sign⟩

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16000 in
theorem checked_pairs : ∀ i ∈ List.range 716, load db i = masks.allowed (code i) :=
  by decide +kernel

theorem verified : Verified grid 13 := by
  refine Masks.verified checked_masks checked_pairs ?_
  intro B A F L stream sup ok
  simp only [certify] at ok
  split at ok
  · split at ok
    · exact chain_sound sup (by assumption)
    contradiction
  · split at ok
    · exact testTree_sound sup (by assumption)
    contradiction

end Beavers.Small.Cover.Six
