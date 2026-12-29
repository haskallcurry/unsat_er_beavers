import Beavers.CoverSix

/-! Check the packed tables of faces, incidence masks and literals
against the definitions of valid clauses and falsifying vertices. -/
namespace Beavers.Small.Cover.Six

set_option maxHeartbeats 80000000
set_option maxRecDepth 16000

private theorem indices : ∀ c ∈ List.range 4096, Valid 6 c →
    slot c < 716 ∧ code (slot c) = c := by decide +kernel

theorem index_ok {c} (h : Valid 6 c) : slot c < 716 ∧ code (slot c) = c :=
  indices c (List.mem_range.mpr h.1) h

private theorem entries : ∀ i ∈ List.range 716, ∀ v ∈ List.range 64,
    ((face i).testBit v ↔ Hits 6 (code i) v) ∧
    ((face i).testBit v → (load through v).testBit i) := by decide +kernel

theorem hit_iff {c v} (h : Valid 6 c) (lt : v < 64) :
    (face (slot c)).testBit v ↔ Hits 6 c v := by
  have t := (entries _ (List.mem_range.mpr (index_ok h).1) v (List.mem_range.mpr lt)).1
  rwa [(index_ok h).2] at t

theorem in_through {c v} (h : Valid 6 c) (lt : v < 64) (t : Hits 6 c v) :
    (load through v).testBit (slot c) :=
  (entries _ (List.mem_range.mpr (index_ok h).1) v (List.mem_range.mpr lt)).2 ((hit_iff h lt).mpr t)

private theorem signs : ∀ i ∈ List.range 716, ∀ j ∈ List.range 12,
    (load literals j).testBit i = (code i).testBit j := by decide +kernel

theorem sign {c j} (h : Valid 6 c) (lt : j < 12) :
    (load literals j).testBit (slot c) = c.testBit j := by
  have t := signs _ (List.mem_range.mpr (index_ok h).1) j (List.mem_range.mpr lt)
  rwa [(index_ok h).2] at t

private theorem rebuild : ∀ c ∈ List.range 4096, Valid 6 c →
    part 6 c 0 ||| part 6 c 1 ||| part 6 c 2 ||| part 6 c 3 ||| part 6 c 4 ||| part 6 c 5 = c :=
  by decide +kernel

theorem hull_eq : IsHull 6 hull := by
  intro c mask valid bound fit span
  unfold hull
  rw [axis_eq bound fit span 0 (by decide) _ (by decide),
      axis_eq bound fit span 1 (by decide) _ (by decide),
      axis_eq bound fit span 2 (by decide) _ (by decide),
      axis_eq bound fit span 3 (by decide) _ (by decide),
      axis_eq bound fit span 4 (by decide) _ (by decide),
      axis_eq bound fit span 5 (by decide) _ (by decide)]
  exact rebuild c (List.mem_range.mpr valid.1) valid

end Beavers.Small.Cover.Six
