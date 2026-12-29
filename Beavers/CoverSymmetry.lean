import Beavers.CoverChange
import Beavers.CoverCases

/-! A binary and two companions leave three coordinates
which can still be permuted and complemented. Check the twenty
representatives by normalizing the two extra patterns. -/
namespace Beavers.Small.Cover.Five

private def count (d : Nat) :=
  ((List.range 3).filter fun j => d.testBit j || d.testBit (5+j)).length

private def normal (d e : Nat) : Change :=
  let swap := decide (count d < count e)
  let x := if swap then e else d
  let y := if swap then d else e
  -- In descending coordinate order put equal signs first, then
  -- opposite signs, followed by coordinates used by just one face.
  let key := fun j =>
    if x.testBit j || x.testBit (5+j) then
      if y.testBit j || y.testBit (5+j) then (if x.testBit j == y.testBit j then 4 else 3)
      else 2
    else if y.testBit j || y.testBit (5+j) then 1 else 0
  let a := if key 0 ≤ key 1 then 0 else 1
  let b := 1-a
  let perm := if key 2 ≤ key a then [2,a,b] else
    if key 2 ≤ key b then [a,2,b] else [a,b,2]
  let ix := fun i => if i < 3 then perm[i]?.getD 0 else if swap then 7-i else i
  ⟨ix,fun i => i < 3 && (x.testBit (ix i) || (!x.testBit (5+ix i) && y.testBit (ix i))),swap⟩

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
private theorem normalized :
    ∀ d ∈ (List.range 1024).filter (fun x => decide (Left 3 x)),
    ∀ e ∈ (List.range 1024).filter (fun x => decide (Right 3 x)),
    (normal d e).Good 5 ∧ Root 3 (normal d e) d e ∈ roots := by decide +kernel

theorem representative : Representatives 3 roots := fun {d e} a b =>
  ⟨_,normalized d (List.mem_filter.mpr ⟨List.mem_range.mpr a.1.1,decide_eq_true a⟩)
    e (List.mem_filter.mpr ⟨List.mem_range.mpr b.1.1,decide_eq_true b⟩)⟩

theorem roots_info : ∀ R ∈ roots, R.length = 3 ∧ R.Nodup := by decide +kernel

end Beavers.Small.Cover.Five
