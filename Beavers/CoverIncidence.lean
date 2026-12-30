import Beavers.CoverDemand

/-! Construct the assignment mask for a clause and the candidate mask
for an assignment by intersecting one half-space per coordinate. -/
namespace Beavers.Small.Cover

def points (n : Nat) (axis : Nat → Nat) (c : Nat) : Nat → Nat
  | 0 => cubeMask n
  | j+1 =>
    let mask := points n axis c j
    let pos := if c.testBit j then axis j else cubeMask n
    let neg := if c.testBit (n+j) then cubeMask n ^^^ axis j else cubeMask n
    mask &&& pos &&& neg

theorem points_bound (n axis c k) : points n axis c k < 2^(2^n) := by
  induction k with
  | zero => exact cubeMask_lt _
  | succ k ih =>
    rw [points]
    exact Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_left Nat.and_le_left) ih

theorem points_iff {n axis c v} (a : ∀ j ∈ List.range n, ∀ v ∈ List.range (2^n),
    (axis j : Nat).testBit v = v.testBit j) (b : v < 2^n) :
    (points n axis c n).testBit v ↔ Hits n c v := by
  suffices aux : ∀ k ≤ n, (points n axis c k).testBit v ↔
      ∀ j ∈ List.range k, (c.testBit j → v.testBit j = true) ∧
        (c.testBit (n+j) → v.testBit j = false) from aux n (Nat.le_refl _)
  intro k
  induction k with
  | zero => simp [points,univ b]
  | succ j ih =>
    intro h
    have e := a j (List.mem_range.mpr h) v (List.mem_range.mpr b)
    rw [points,List.range_succ,List.forall_mem_append]
    cases x : c.testBit j <;> cases y : c.testBit (n+j) <;>
      simp [Nat.testBit_and,Nat.testBit_xor,univ b,x,y,e,ih (by omega),and_assoc]

def candidates (n size : Nat) (signs : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => 2^size-1
  | j+1 =>
    let forbidden := if v.testBit j then signs (n+j) else signs j
    candidates n size signs v j &&& ((2^size-1) ^^^ forbidden)

theorem candidates_hit {n size signs v c i} (slot : i < size)
    (sign : ∀ j < n+n, (signs j : Nat).testBit i = c.testBit j) (h : Hits n c v) :
    (candidates n size signs v n).testBit i := by
  suffices aux : ∀ k ≤ n, (candidates n size signs v k).testBit i from aux n (Nat.le_refl _)
  intro k
  induction k with
  | zero => simp [candidates,Nat.testBit_two_pow_sub_one,slot]
  | succ j ih =>
    intro a
    obtain ⟨p,q⟩ := h j (List.mem_range.mpr a)
    rw [candidates,Nat.testBit_and,Bool.and_eq_true]
    refine ⟨ih (by omega),?_⟩
    cases t : v.testBit j
    · simp [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,slot,sign j (by omega)]
      exact Bool.eq_false_iff.mpr (fun x => by have := p x; grind)
    simp [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,slot,sign (n+j) (by omega)]
    exact Bool.eq_false_iff.mpr (fun x => by have := q x; grind)

end Beavers.Small.Cover
