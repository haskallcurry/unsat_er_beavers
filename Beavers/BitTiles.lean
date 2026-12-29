/-! Bit masks for tables indexed by clause code. We use both four-bit
weights and bit sets of arbitrary width. -/
namespace Beavers.Certificate.Packed

/-- Concatenate 2^n copies of a block of width w. -/
def tile (w p : Nat) : Nat → Nat
  | 0 => p
  | n+1 =>
    let u := tile w p n
    u ||| (u <<< (w*2^n))

private theorem tile_bound {w p : Nat} (h : p < 2^w) (n) :
    tile w p n < 2^(w*2^n) := by
  induction n with
  | zero => simpa [tile] using h
  | succ n ih =>
    rw [tile,Nat.two_pow_succ,Nat.mul_add]
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [Nat.shiftLeft_eq,Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

theorem tile_bit {w p : Nat} (h : p < 2^w) {n j} (lt : j < w*2^n) :
    (tile w p n).testBit j = p.testBit (j%w) := by
  induction n generalizing j with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at lt
    rw [tile,Nat.mod_eq_of_lt lt]
  | succ n ih =>
    rw [Nat.two_pow_succ,Nat.mul_add] at lt
    rw [tile,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases b : j < w*2^n
    · simp [ih b,show ¬j ≥ w*2^n by omega]
    · have r : w*2^n ≤ j := Nat.le_of_not_gt b
      have z := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (tile_bound h n) (Nat.pow_le_pow_right (by decide : 0 < 2) r))
      have e : (j-w*2^n)%w = j%w := by
        simpa only [Nat.sub_add_cancel r] using (Nat.add_mul_mod_self_left (j-w*2^n) w (2^n)).symm
      simp only [z,r,decide_true,Bool.true_and,Bool.false_or,ih (show j-w*2^n < w*2^n by omega),e]

/-- Mask out codes in which bit i is already set. -/
def absent (w n i : Nat) :=
  tile (w*2^(i+1)) (2^(w*2^i)-1) (n-(i+1))

private theorem remainder {w j} (h : j < w) (c d : Nat) (pos : 0 < d) :
    (w*c+j)%(w*d) = w*(c%d)+j := by
  have b : w*(c%d)+j < w*d := by
    have t := Nat.mul_le_mul_left w (show c%d+1 ≤ d from Nat.mod_lt c pos)
    rw [Nat.mul_add,Nat.mul_one] at t
    omega
  have eq : w*(c%d)+j+w*d*(c/d) = w*c+j := by
    rw [Nat.add_right_comm,Nat.mul_assoc,← Nat.mul_add,Nat.mod_add_div]
  exact (congrArg (· % (w*d)) eq).symm.trans
    ((Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt b))

theorem absent_bit {w n i c j : Nat} (b : c < 2^n) (l : i < n) (h : j < w) :
    (absent w n i).testBit (w*c+j) = !(c.testBit i) := by
  have t := Nat.mul_le_mul_left w (show c+1 ≤ 2^n from b)
  rw [Nat.mul_add,Nat.mul_one] at t
  have size : w*c+j < w*2^(i+1)*2^(n-(i+1)) := by
    rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le l]
    omega
  have s : 2^(w*2^i)-1 < 2^(w*2^(i+1)) := by
    have : 0 < 2^(w*2^i) := Nat.two_pow_pos _
    apply Nat.lt_of_lt_of_le (show 2^(w*2^i)-1 < 2^(w*2^i) by omega)
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [absent,tile_bit s size,Nat.testBit_two_pow_sub_one,remainder h _ _ (Nat.two_pow_pos _)]
  have e : (c%2^(i+1)).testBit i = c.testBit i := by simp
  by_cases r : c%2^(i+1) < 2^i
  · have f := Nat.mul_le_mul_left w (show c%2^(i+1)+1 ≤ 2^i from r)
    rw [Nat.mul_add,Nat.mul_one] at f
    rw [← e,Nat.testBit_lt_two_pow r,decide_eq_true (by omega)]
    rfl
  · have f := Nat.mul_le_mul_left w (Nat.le_of_not_gt r)
    rw [← e,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
      (Nat.le_of_not_gt r) (Nat.mod_lt _ (Nat.two_pow_pos _)),decide_eq_false (by omega)]
    rfl

theorem set_digit {c i : Nat} (h : c.testBit i = false) : c ||| 2^i = c+2^i := by
  let d := c%2^(i+1)
  have lim : d < 2^(i+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have lt : d < 2^i := by
    refine Nat.lt_of_not_ge fun r => ?_
    have t := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt r lim
    simp [d,h] at t
  have b : d+2^i < 2^(i+1) := by rw [Nat.two_pow_succ]; omega
  let a := c/2^(i+1)
  have e : c = 2^(i+1)*a+d := (Nat.div_add_mod _ _).symm
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or,e,Nat.add_assoc,Nat.testBit_two_pow_mul_add _ lim,
    Nat.testBit_two_pow_mul_add _ b]
  by_cases t : j < i+1
  · simp only [t,↓reduceIte,← Nat.or_two_pow_eq_add_of_lt lt,Nat.testBit_or]
  · simp [t,show i ≠ j by omega]

end Beavers.Certificate.Packed
