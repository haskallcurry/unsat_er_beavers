import Beavers.CoverSixSound
import Beavers.CoverProtect
import Beavers.CoverSplit
import Beavers.CoverCoords

/-! Ten clauses on six variables. Reuse the six-dimensional incidence
tables. Each leaf checks a resolution tree of cost at most 16 or a
sequence of trees with one or two reusable intermediate results. -/
namespace Beavers.Small.Cover.Six.Ten

def half : Nat → Nat
  | 0 => 0xAAAAAAAAAAAAAAAA
  | 1 => 0xCCCCCCCCCCCCCCCC
  | 2 => 0xF0F0F0F0F0F0F0F0
  | 3 => 0xFF00FF00FF00FF00
  | 4 => 0xFFFF0000FFFF0000
  | _ => 0xFFFFFFFF00000000

def read (s : Nat) := lookup (s &&& 255) fun a =>
  if a < 88 then Query.single a (s >>> 8)
  else if a < 96 then .clipped (a-88) (s >>> 8)
  else .group 8 ((a-96)/15) ((a-96)%15) (s >>> 8)

def certify (L : List Nat) (s : Nat) :=
  if s &&& 3 == 0 then
    if (testTree 6 16 4 L 0 (s >>> 2) 7).1 ≤ 16 then s >>> 136 else 0
  else
    let x := s >>> 2 &&& 4095
    let y := s >>> 14 &&& 4095
    let t := if s &&& 3 == 1 then chain 6 16 7 L (s >>> 14) [x]
             else chain 6 16 7 L (s >>> 26) [x,y]
    if t ≤ 16 then s >>> 208 else 0

def grid := masks.protectedGrid half (load db) read certify

set_option maxHeartbeats 80000000
set_option maxRecDepth 32000

private theorem rows : ∀ i ∈ List.range 716, ∀ v ∈ List.range 64,
    (load through v).testBit i → Hits 6 (code i) v := by decide +kernel

private theorem exact_rows : masks.Exact half := by
  constructor
  · have h : ∀ i ∈ List.range 6, ∀ v ∈ List.range 64,
        (half i).testBit v = v.testBit i := by decide +kernel
    exact fun i a v b => h i (List.mem_range.mpr a) v (List.mem_range.mpr b)
  · intro c v t a hit
    have := rows _ (List.mem_range.mpr (index_ok t).1) v (List.mem_range.mpr a) hit
    rwa [(index_ok t).2] at this

theorem verified : Verified grid 16 := by
  apply Masks.protected_ok exact_rows
  refine Masks.verified checked_masks checked_pairs ?_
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

/-- The first 60 slots are the binary clauses. -/
def wideMask := (2^716-1) ^^^ (2^60-1)

def plan (wide : Bool) : Plan :=
  ⟨grid,load through,if wide then wideMask else 2^grid.size-1,10,16⟩

theorem sound (wide) : (plan wide).Sound := ⟨verified,in_through⟩

abbrev Solved (wide : Bool) := (plan wide).Solved
abbrev Children (wide : Bool) := (plan wide).Children

theorem batch_ok {wide R cs} (streams : List Nat) (small : R.length + 2 ≤ 10)
    (ok : (plan wide).batch R cs streams) : Children wide R cs :=
  Plan.batch_ok (sound wide) streams small ok

theorem split_ok {wide R cs} (v moves : Nat) (all : Children wide R cs)
    (ok : (plan wide).checkSplit R cs v moves) : Solved wide R :=
  Plan.split_ok (sound wide) v moves all ok

set_option exponentiation.threshold 4096 in
theorem binary {R} (h : Solved false R) : Handles 6 10 16 R :=
  Plan.all_slots (sound false) rfl h

private theorem normalized : ∀ c ∈ List.range 4096, Valid 6 c → 3 ≤ (coords 6 c).length →
    wideMask.testBit (slot c) ∧ ((coords 6 c).length = 3 →
      (normal 6 c).Good 6 ∧ (normal 6 c).trans 6 c = 3584) := by decide +kernel

theorem wide {F A L C} (s : Solved true [3584]) (h : Input F A L)
    (dim : L.length = 6) (len : F.length = 10) (c : C ∈ F) (w : (vars C L).length ≤ 3)
    (big : ∀ D ∈ F, 3 ≤ (vars D L).length) : Prove F A 16 := by
  have key {B} (b : Basis 6 B L) {D} (d : D ∈ F) :=
    normalized _ (List.mem_range.mpr (h.valid b d).1) (h.valid b d)
      (by rw [width b h.core.nd D]; exact big _ d)
  obtain ⟨B,b⟩ := start (by decide : 0 < 6) h.core.nd dim
  obtain ⟨good,eq⟩ := (key b c).2 (by rw [width b h.core.nd]; exact Nat.le_antisymm w (big C c))
  apply s h (Change.basis good b) len
  · intro D d t m
    obtain ⟨E,e,rfl⟩ := List.mem_map.mp m
    exact (key d e).1
  · refine List.cons_subset.mpr ⟨?_,by simp⟩
    exact List.mem_map.mpr ⟨C,c,(Change.apply_code good B C).trans eq⟩

end Beavers.Small.Cover.Six.Ten
