import Beavers.CoverCheck

/-! Check the packed tables against literal semantics. In a saturated
input, the private vertices of a face span that face. This survives
discarding any of the other clauses, which gives a pairwise test for
the candidates at every search node. -/
namespace Beavers.Small.Cover

def Valid (c : Nat) : Prop :=
  c < 1024 ∧ c ≠ 0 ∧ ∀ j ∈ List.range 5,
    (c.testBit j → c.testBit (5+j) = false) ∧ c ≠ 2^j ∧ c ≠ 2^(5+j)

def Hits (c v : Nat) : Prop :=
  ∀ j ∈ List.range 5, (c.testBit j → v.testBit j = true) ∧
    (c.testBit (5+j) → v.testBit j = false)

instance (c) : Decidable (Valid c) := by unfold Valid; infer_instance
instance (c v) : Decidable (Hits c v) := by unfold Hits; infer_instance

private theorem indices : ∀ c ∈ List.range 1024, Valid c →
    slot c < 232 ∧ code (slot c) = c := by decide +kernel

theorem Valid.index {c} (h : Valid c) : slot c < 232 ∧ code (slot c) = c :=
  indices c (List.mem_range.mpr h.1) h

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
private theorem entries : ∀ i ∈ List.range 232, ∀ v ∈ List.range 32,
    ((face i).testBit v ↔ Hits (code i) v) ∧
    ((face i).testBit v → (load through v).testBit i) := by decide +kernel

theorem Valid.hit_iff {c v} (h : Valid c) (lt : v < 32) :
    (Cover.face (slot c)).testBit v ↔ Hits c v := by
  have t := (entries _ (List.mem_range.mpr h.index.1) v (List.mem_range.mpr lt)).1
  rwa [h.index.2] at t

theorem Valid.in_through {c v} (h : Valid c) (lt : v < 32) (t : Hits c v) :
    (load Cover.through v).testBit (slot c) :=
  (entries _ (List.mem_range.mpr h.index.1) v (List.mem_range.mpr lt)).2 ((h.hit_iff lt).mpr t)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
private theorem compatible : ∀ i ∈ List.range 232, ∀ j ∈ List.range 232,
    (load db i).testBit j ∨
    hull (face i &&& (4294967295 ^^^ face j)) ≠ code i ∨
    hull (face j &&& (4294967295 ^^^ face i)) ≠ code j := by decide +kernel

theorem Valid.pair {c d} (h : Valid c) (k : Valid d)
    (x : hull (face (slot c) &&& (4294967295 ^^^ face (slot d))) = c)
    (y : hull (face (slot d) &&& (4294967295 ^^^ face (slot c))) = d) :
    (load db (slot c)).testBit (slot d) := by
  have t := compatible _ (List.mem_range.mpr h.index.1) _ (List.mem_range.mpr k.index.1)
  rw [h.index.2,k.index.2,x,y] at t
  exact t.resolve_right (by simp)

end Beavers.Small.Cover
