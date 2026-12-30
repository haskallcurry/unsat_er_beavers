import Beavers.CoverTransform

/-! First normalize the left companion of a binary. Then normalize both
companions together. The second pass may interchange the two sides. -/
namespace Beavers.Small.Cover

namespace Normalize

private def count (t d : Nat) :=
  ((List.range t).filter fun j => d.testBit j || d.testBit (t+2+j)).length

private def insertAtKey (key : Nat → Nat) (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js => if key i ≤ key j then i :: j :: js else j :: insertAtKey key i js

def normal (t d e : Nat) : Change :=
  let n := t+2
  let swap := decide (count t d < count t e)
  let x := if swap then e else d
  let y := if swap then d else e
  -- In descending coordinate order put equal signs first, then
  -- opposite signs, followed by coordinates used by just one face.
  let key := fun j =>
    if x.testBit j || x.testBit (n+j) then
      if y.testBit j || y.testBit (n+j) then (if x.testBit j == y.testBit j then 4 else 3)
      else 2
    else if y.testBit j || y.testBit (n+j) then 1 else 0
  let perm := (List.range t).foldr (insertAtKey key) []
  let ix := fun i => if i < t then perm[i]?.getD 0 else if swap then t+t+1-i else i
  ⟨ix,fun i => i < t && (x.testBit (ix i) || (!x.testBit (n+ix i) && y.testBit (ix i))),swap⟩

def firstChange (t d : Nat) := normal t d (rightPair t)

def LeftCheck (t : Nat) (prefixes : List Nat) :=
  ∀ d ∈ (List.range (2^((t+2)+(t+2)))).filter (fun x => decide (Left t x)),
    let r := firstChange t d
    r.Good (t+2) ∧ r.trans (t+2) (anchor t) = anchor t ∧
      r.trans (t+2) (rightPair t) = rightPair t ∧ r.trans (t+2) d ∈ prefixes

def BothCheck (t : Nat) (prefixes : List Nat) (roots : List (List Nat)) :=
  ∀ d ∈ prefixes,
  ∀ e ∈ (List.range (2^((t+2)+(t+2)))).filter (fun x => decide (Right t x)),
    (normal t d e).Good (t+2) ∧ Root t (normal t d e) d e ∈ roots

instance (t p) : Decidable (LeftCheck t p) := by unfold LeftCheck; infer_instance
instance (t p r) : Decidable (BothCheck t p r) := by unfold BothCheck; infer_instance

theorem representative {t p roots} (left : LeftCheck t p) (both : BothCheck t p roots) :
    Representatives t roots := by
  intro d e a b
  let r := firstChange t d
  obtain ⟨good,fixed,keep,canon⟩ :=
    left d (List.mem_filter.mpr ⟨List.mem_range.mpr a.1.1,decide_eq_true a⟩)
  have u := Change.right good b keep
  let s := normal t (r.trans (t+2) d) (r.trans (t+2) e)
  obtain ⟨g,m⟩ := both _ canon _
    (List.mem_filter.mpr ⟨List.mem_range.mpr u.1.1,decide_eq_true u⟩)
  refine ⟨r.thenChange s,Change.good_then good g,?_⟩
  suffices v : Root t (r.thenChange s) d e = Root t s (r.trans (t+2) d) (r.trans (t+2) e) by
    rw [v]
    exact m
  have eq : (r.thenChange s).swap = s.swap := rfl
  change r.trans (t+2) (anchor t) = _ at fixed
  change s.Good (t+2) at g
  unfold Root
  rw [eq]
  cases x : s.swap <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
    rw [Change.apply_then r g, fixed, Change.apply_then r g, Change.apply_then r g]

end Normalize
end Beavers.Small.Cover
