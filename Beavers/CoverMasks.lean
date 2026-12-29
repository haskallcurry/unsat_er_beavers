import Beavers.CoverFive
import Beavers.CoverSound

/-! Check the packed tables against literal semantics. In a saturated
input, the private vertices of a face span that face. This survives
discarding any of the other clauses, which gives a pairwise test for
the candidates at every search node. -/
namespace Beavers.Small.Cover.Five

private theorem indices : ∀ c ∈ List.range 1024, Valid 5 c →
    slot c < 232 ∧ code (slot c) = c := by decide +kernel

theorem index_ok {c} (h : Valid 5 c) : slot c < 232 ∧ code (slot c) = c :=
  indices c (List.mem_range.mpr h.1) h

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
private theorem entries : ∀ i ∈ List.range 232, ∀ v ∈ List.range 32,
    ((face i).testBit v ↔ Hits 5 (code i) v) ∧
    ((face i).testBit v → (load through v).testBit i) := by decide +kernel

theorem hit_iff {c v} (h : Valid 5 c) (lt : v < 32) :
    (face (slot c)).testBit v ↔ Hits 5 c v := by
  have t := (entries _ (List.mem_range.mpr (index_ok h).1) v (List.mem_range.mpr lt)).1
  rwa [(index_ok h).2] at t

theorem in_through {c v} (h : Valid 5 c) (lt : v < 32) (t : Hits 5 c v) :
    (load through v).testBit (slot c) :=
  (entries _ (List.mem_range.mpr (index_ok h).1) v (List.mem_range.mpr lt)).2 ((hit_iff h lt).mpr t)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
private theorem compatible : ∀ i ∈ List.range 232, ∀ j ∈ List.range 232,
    (load db i).testBit j ∨
    hull (face i &&& (4294967295 ^^^ face j)) ≠ code i ∨
    hull (face j &&& (4294967295 ^^^ face i)) ≠ code j := by decide +kernel

theorem pair {c d} (h : Valid 5 c) (k : Valid 5 d)
    (x : hull (face (slot c) &&& (4294967295 ^^^ face (slot d))) = c)
    (y : hull (face (slot d) &&& (4294967295 ^^^ face (slot c))) = d) :
    (load db (slot c)).testBit (slot d) := by
  have t := compatible _ (List.mem_range.mpr (index_ok h).1) _ (List.mem_range.mpr (index_ok k).1)
  rw [(index_ok h).2,(index_ok k).2,x,y] at t
  exact t.resolve_right (by simp)


private theorem rebuild : ∀ c ∈ List.range 1024, Valid 5 c →
    part 5 c 0 ||| part 5 c 1 ||| part 5 c 2 ||| part 5 c 3 ||| part 5 c 4 = c :=
  by decide +kernel

theorem hull_eq : IsHull 5 hull := by
  intro c mask valid bound fit span
  unfold hull
  rw [axis_eq bound fit span 0 (by decide) _ (by decide),
      axis_eq bound fit span 1 (by decide) _ (by decide),
      axis_eq bound fit span 2 (by decide) _ (by decide),
      axis_eq bound fit span 3 (by decide) _ (by decide),
      axis_eq bound fit span 4 (by decide) _ (by decide)]
  exact rebuild c (List.mem_range.mpr valid.1) valid

theorem tables : Tables grid :=
  ⟨by decide,index_ok,fun _ => Nat.lt_of_le_of_lt Nat.and_le_right (by decide),hit_iff,hull_eq⟩

theorem verified : Verified grid 10 := by
  refine ⟨tables,?_,?_,?_⟩
  · intro T c d h m n ne
    exact pair (h.valid _ m) (h.valid _ n) (tables.apart h m n ne) (tables.apart h n m (Ne.symm ne))
  · intro T L opts stream k h sub _ _ active ok
    let v := stream &&& 31
    have a : v < 32 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have z : (grid.uncovered L).testBit v := by
      apply Decidable.byContradiction
      intro no
      unfold v at no
      exact ok (by change (query L (grid.uncovered L) opts stream k).2 = 0; simp [query,no])
    obtain ⟨c,m,p⟩ := h.cover v a
    have u : c ∉ L := fun b => (tables.open_iff h sub a).mp z _ b p
    refine ⟨c,m,u,?_⟩
    change (query L (grid.uncovered L) opts stream k).1.testBit (slot c)
    have mem : opts.testBit (slot c) := active _ m u
    unfold v at z
    simp only [query,z,↓reduceIte,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨in_through (h.valid _ m) a p,mem⟩
  · intro B A F L stream sup ok
    change certify L stream ≠ 0 at ok
    unfold certify at ok
    split at ok
    · exact testTree_sound sup (by assumption)
    · contradiction

end Beavers.Small.Cover.Five
