import Beavers.CoverSeven
import Beavers.CoverDemandSound

/-! Correctness of the seven-dimensional masks and proof decoder. -/
namespace Beavers.Small.Cover.Seven

set_option maxHeartbeats 80000000
set_option maxRecDepth 36000

private theorem indices : ∀ c ∈ List.range 16384, Valid 7 c →
    slot c < 2172 ∧ code (slot c) = c := by decide +kernel

theorem index_ok {c} (h : Valid 7 c) : slot c < 2172 ∧ code (slot c) = c :=
  indices c (List.mem_range.mpr h.1) h

private theorem axis_bits : ∀ j ∈ List.range 7, ∀ v ∈ List.range 128,
    (half j).testBit v = v.testBit j := by decide +kernel

theorem hit_iff {c v} (h : Valid 7 c) (lt : v < 128) :
    (face (slot c)).testBit v ↔ Hits 7 c v := by
  rw [face,lookup_eq,(index_ok h).2]
  exact points_iff axis_bits lt

private theorem columns : ∀ i ∈ List.range 2172, ∀ j ∈ List.range 14,
    (signs j).testBit i = (code i).testBit j := by decide +kernel

theorem sign {c j} (h : Valid 7 c) (lt : j < 14) :
    (signs j).testBit (slot c) = c.testBit j := by
  have t := columns _ (List.mem_range.mpr (index_ok h).1) j (List.mem_range.mpr lt)
  rwa [(index_ok h).2] at t

private theorem rebuild : ∀ c ∈ List.range 16384, Valid 7 c →
    part 7 c 0 ||| part 7 c 1 ||| part 7 c 2 ||| part 7 c 3 ||| part 7 c 4 |||
      part 7 c 5 ||| part 7 c 6 = c := by decide +kernel

theorem hull_eq : IsHull 7 hull := by
  intro c mask valid bound fit span
  unfold hull
  rw [axis_eq bound fit span 0 (by decide) _ (axis_bits 0 (by decide)),
      axis_eq bound fit span 1 (by decide) _ (axis_bits 1 (by decide)),
      axis_eq bound fit span 2 (by decide) _ (axis_bits 2 (by decide)),
      axis_eq bound fit span 3 (by decide) _ (axis_bits 3 (by decide)),
      axis_eq bound fit span 4 (by decide) _ (axis_bits 4 (by decide)),
      axis_eq bound fit span 5 (by decide) _ (axis_bits 5 (by decide)),
      axis_eq bound fit span 6 (by decide) _ (axis_bits 6 (by decide))]
  exact rebuild c (List.mem_range.mpr valid.1) valid

theorem checked_masks : masks.Checked := by
  refine ⟨by decide,index_ok,fun _ => points_bound ..,hit_iff,hull_eq,?_,sign⟩
  intro c v h _ p
  exact candidates_hit (index_ok h).1 (fun _ => sign h) p

theorem verified : Verified grid 15 := by
  refine Masks.verified checked_masks (fun _ _ => rfl) ?_
  intro B A F L stream sup ok
  simp only [certify] at ok
  split at ok
  · split at ok
    · exact testTree_sound sup (by assumption)
    contradiction
  · split at ok <;> split at ok
    · exact chain_sound sup (by assumption)
    · contradiction
    · exact chain_sound sup (by assumption)
    · contradiction

end Beavers.Small.Cover.Seven
