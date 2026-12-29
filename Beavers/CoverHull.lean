import Beavers.CoverCheck

namespace Beavers.Small.Cover

def axis (d live half i : Nat) :=
  if live &&& half == live then 2^i else if live &&& half == 0 then 2^(d+i) else 0

def part (d c i : Nat) :=
  if c.testBit i then 2^i else if c.testBit (d+i) then 2^(d+i) else 0

theorem out_of_range {k mask j} (b : mask < 2^k) (out : ¬ j < k) : mask.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by omega)))

theorem univ {d v} (h : v < 2^d) : (cubeMask d).testBit v = true := by
  rw [cubeMask,Nat.testBit_two_pow_sub_one,decide_eq_true h]

theorem cubeMask_lt (d : Nat) : cubeMask d < 2^(2^d) := by
  have := Nat.two_pow_pos (2^d)
  unfold cubeMask; omega

def IsHull (d : Nat) (hull : Nat → Nat) : Prop :=
  ∀ {c mask}, Valid d c → mask < 2^(2^d) →
    (∀ v < 2^d, mask.testBit v → Hits d c v) →
    Spans d c (fun v => mask.testBit v) → hull mask = c

theorem axis_eq {d c mask : Nat} (bound : mask < 2^(2^d))
    (fit : ∀ v < 2^d, mask.testBit v → Hits d c v)
    (span : Spans d c (fun v => mask.testBit v))
    (j) (m : j ∈ List.range d) (half : Nat)
    (bits : ∀ v ∈ List.range (2^d), half.testBit v = v.testBit j) :
    axis d mask half j = part d c j := by
  have pos : mask &&& half = mask ↔ c.testBit j = true := by
    constructor
    · intro e
      apply Decidable.byContradiction
      intro no
      have n := Bool.eq_false_iff.mpr no
      obtain ⟨v,a,b,t⟩ := (span _ m).1 n
      have := congrArg (fun w : Nat => w.testBit v) e
      simp [Nat.testBit_and,b,bits v (List.mem_range.mpr a),t] at this
    · intro p
      apply Nat.eq_of_testBit_eq
      intro v
      rw [Nat.testBit_and]
      by_cases a : v < 2^d
      · rw [bits v (List.mem_range.mpr a)]
        by_cases b : mask.testBit v
        · simp [b,(fit _ a b j m).1 p]
        simp [b]
      · simp [out_of_range bound a]
  have neg : mask &&& half = 0 ↔ c.testBit (d+j) = true := by
    constructor
    · intro e
      apply Decidable.byContradiction
      intro no
      have n := Bool.eq_false_iff.mpr no
      obtain ⟨v,a,b,t⟩ := (span _ m).2 n
      have := congrArg (fun w : Nat => w.testBit v) e
      simp [Nat.testBit_and,b,bits v (List.mem_range.mpr a),t] at this
    · intro p
      apply Nat.eq_of_testBit_eq
      intro v
      rw [Nat.testBit_and]
      by_cases a : v < 2^d
      · rw [bits v (List.mem_range.mpr a)]
        by_cases b : mask.testBit v
        · simp [(fit _ a b j m).2 p]
        simp [b]
      · simp [out_of_range bound a]
  simp [axis,part,pos,neg]

end Beavers.Small.Cover
