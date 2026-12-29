import Beavers.CoverTransform
import Beavers.CoverSixData

/-! A binary and two companions leave four coordinates
which can still be permuted and complemented. Check the 41
representatives by normalizing the two extra patterns. -/
namespace Beavers.Small.Cover.Six

private def count (d : Nat) :=
  ((List.range 4).filter fun j => d.testBit j || d.testBit (6+j)).length

private def normal (d e : Nat) : Change :=
  let swap := decide (count d < count e)
  let x := if swap then e else d
  let y := if swap then d else e
  -- In descending coordinate order put equal signs first, then
  -- opposite signs, followed by coordinates used by just one face.
  let key := fun j =>
    if x.testBit j || x.testBit (6+j) then
      if y.testBit j || y.testBit (6+j) then (if x.testBit j == y.testBit j then 4 else 3)
      else 2
    else if y.testBit j || y.testBit (6+j) then 1 else 0
  let a := if key 0 ≤ key 1 then 0 else 1
  let b := 1-a
  let c := if key 2 ≤ key 3 then 2 else 3
  let d := 5-c
  let perm := if key b ≤ key c then [a,b,c,d] else
    if key d ≤ key a then [c,d,a,b] else
    if key a ≤ key c then (if key b ≤ key d then [a,c,b,d] else [a,c,d,b]) else
      if key b ≤ key d then [c,a,b,d] else [c,a,d,b]
  let ix := fun i => if i < 4 then perm[i]?.getD 0 else if swap then 9-i else i
  ⟨ix,fun i => i < 4 && (x.testBit (ix i) || (!x.testBit (6+ix i) && y.testBit (ix i))),swap⟩

-- First put the left companion into one of four shapes. The right
-- companion remains arbitrary, so we only have to normalize 4 × 80 pairs.
private def prefixes : List Nat := [2576,2832,2960,3024]
private def firstChange (d : Nat) := normal d (rightPair 4)

set_option maxHeartbeats 80000000
set_option maxRecDepth 16000
private theorem normalized_left :
    ∀ d ∈ (List.range 4096).filter (fun x => decide (Left 4 x)),
    let r := firstChange d
    r.Good 6 ∧ r.trans 6 (anchor 4) = anchor 4 ∧ r.trans 6 (rightPair 4) = rightPair 4 ∧
      r.trans 6 d ∈ prefixes := by decide +kernel

private theorem normalized :
    ∀ d ∈ prefixes,
    ∀ e ∈ (List.range 4096).filter (fun x => decide (Right 4 x)),
    (normal d e).Good 6 ∧ Root 4 (normal d e) d e ∈ roots := by decide +kernel

theorem representative : Representatives 4 roots := by
  intro d e a b
  let r := firstChange d
  obtain ⟨good,fixed,keep,canon⟩ :=
    normalized_left d (List.mem_filter.mpr ⟨List.mem_range.mpr a.1.1,decide_eq_true a⟩)
  have u := Change.right good b keep
  let s := normal (r.trans 6 d) (r.trans 6 e)
  obtain ⟨g,m⟩ := normalized _ canon _
    (List.mem_filter.mpr ⟨List.mem_range.mpr u.1.1,decide_eq_true u⟩)
  refine ⟨r.thenChange s,Change.good_then good g,?_⟩
  suffices v : Root 4 (r.thenChange s) d e = Root 4 s (r.trans 6 d) (r.trans 6 e) by
    rw [v]
    exact m
  have eq : (r.thenChange s).swap = s.swap := rfl
  change r.trans 6 (anchor 4) = _ at fixed
  change s.Good 6 at g
  unfold Root
  rw [eq]
  cases x : s.swap <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
    rw [Change.apply_then r g, fixed, Change.apply_then r g, Change.apply_then r g]

theorem roots_info : ∀ R ∈ roots, R.length = 3 ∧ R.Nodup := by decide +kernel

end Beavers.Small.Cover.Six
