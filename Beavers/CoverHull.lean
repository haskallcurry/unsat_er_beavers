import Beavers.CoverMasks

namespace Beavers.Small.Cover

/-- Each missing literal can be true somewhere among the private
vertices of the clause. -/
def Spans (c : Nat) (P : Nat → Prop) : Prop :=
  ∀ j ∈ List.range 5,
    (c.testBit j = false → ∃ v < 32, P v ∧ v.testBit j = false) ∧
    (c.testBit (5+j) = false → ∃ v < 32, P v ∧ v.testBit j = true)

theorem Spans.mono {c P Q} (h : Spans c P) (sub : ∀ v < 32, P v → Q v) :
    Spans c Q := by
  intro j m
  obtain ⟨p,q⟩ := h j m
  constructor
  · intro n
    obtain ⟨v,a,b,e⟩ := p n
    exact ⟨v,a,sub _ a b,e⟩
  · intro n
    obtain ⟨v,a,b,e⟩ := q n
    exact ⟨v,a,sub _ a b,e⟩

private def part (c i : Nat) :=
  if c.testBit i then 2^i else if c.testBit (5+i) then 32 <<< i else 0

private theorem rebuild : ∀ c ∈ List.range 1024, Valid c →
    part c 0 ||| part c 1 ||| part c 2 ||| part c 3 ||| part c 4 = c := by decide +kernel

theorem out_of_range {mask j} (b : mask < 2^32) (out : ¬ j < 32) : mask.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by omega)))

theorem univ {v} (h : v < 32) : (4294967295 : Nat).testBit v = true := by
  change (2^32-1 : Nat).testBit v = true
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true h]

theorem hull_eq {c mask : Nat} (valid : Valid c) (bound : mask < 2^32)
    (fit : ∀ v < 32, mask.testBit v → Hits c v)
    (span : Spans c (fun v => mask.testBit v)) : hull mask = c := by
  have axis_eq (j) (m : j ∈ List.range 5) (half : Nat)
      (bits : ∀ v ∈ List.range 32, half.testBit v = v.testBit j) : axis mask half j = part c j := by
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
        by_cases a : v < 32
        · rw [bits v (List.mem_range.mpr a)]
          by_cases b : mask.testBit v
          · simp [b,(fit _ a b j m).1 p]
          simp [b]
        · simp [out_of_range bound a]
    have neg : mask &&& half = 0 ↔ c.testBit (5+j) = true := by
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
        by_cases a : v < 32
        · rw [bits v (List.mem_range.mpr a)]
          by_cases b : mask.testBit v
          · simp [(fit _ a b j m).2 p]
          simp [b]
        · simp [out_of_range bound a]
    simp [axis,part,pos,neg]
  unfold hull
  rw [axis_eq 0 (by decide) _ (by decide),axis_eq 1 (by decide) _ (by decide),
      axis_eq 2 (by decide) _ (by decide),axis_eq 3 (by decide) _ (by decide),
      axis_eq 4 (by decide) _ (by decide)]
  exact rebuild c (List.mem_range.mpr valid.1) valid

end Beavers.Small.Cover
