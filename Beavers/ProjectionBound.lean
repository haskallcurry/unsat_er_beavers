import Beavers.ProjectionUpper

/-! These formulas force a number of resolutions arbitrarily close
to the input literal count, but have ordinary proofs shorter than it. -/
namespace Beavers.Projection

variable {k q : Nat}

theorem length_eq (h : 2 ≤ k) (p : k*k = 2*q) :
    length k q = k*q + q^k * (k+2) := by
  have eq : k*q^(k-1)*k = q^k * 2 := by
    rw [Nat.mul_comm k,Nat.mul_assoc,p,Nat.mul_comm 2,← Nat.mul_assoc,
      ← Nat.pow_succ,show (k-1).succ = k by omega]
  rw [length,eq,Nat.mul_add]
  omega

theorem length_le (h : 2 ≤ k) (a : k ≤ q) (p : k*k = 2*q) :
    length k q ≤ q^k * (k+3) := by
  have b : k*q ≤ q^k := by
    have := Nat.pow_le_pow_right (by omega : 0 < q) h
    rw [Nat.pow_two] at this
    exact Nat.le_trans (Nat.mul_le_mul_right q a) this
  rw [length_eq h p,Nat.mul_add,Nat.mul_add]
  omega

theorem close {d} (h : 4*d+2 ≤ k) (a : k ≤ q) (p : k*k = 2*q) :
    d * length k q < (d+1) * lower k q := by
  have pos := Nat.pow_pos (by omega : 0 < q) (n := k)
  have lh := Nat.mul_le_mul_left d (length_le (by omega) a p)
  rw [Nat.mul_left_comm] at lh
  have strict : d*(k+3) < (d+1)*(k-1) := by
    rw [Nat.mul_add,Nat.succ_mul,Nat.mul_sub,Nat.mul_one]
    have := Nat.mul_le_mul_left d (by omega : 1 ≤ k)
    omega
  have u := Nat.mul_lt_mul_of_pos_left strict pos
  rw [lower,Nat.mul_add,Nat.mul_left_comm]
  omega

/-- For every d, some minimally unsatisfiable input requires strictly
more than d/(d+1) times its literal count in resolutions alone. The
ordinary upper bound also rules out superlinear cost for this family. -/
theorem near_linear (d : Nat) :
    ∃ n m F, d < n ∧ Eligible n m F ∧
      (∀ G r e, Derive F G r e → empty ∈ G → d * literalCount n F < (d+1)*r) ∧
      ∃ s, Resolution.Refutes F s ∧ s < literalCount n F := by
  let k := 4*d+4
  let q := k * (2*d+2)
  have h : 4*d+2 ≤ k := by unfold k; omega
  have eq : k*k = 2*q := by
    unfold q; rw [Nat.mul_left_comm]
    congr 1; unfold k; omega
  have a : k ≤ q := by
    have := Nat.mul_le_mul_left k (by omega : 1 ≤ 2*d+2)
    simpa [q] using this
  haveI : NeZero q := ⟨by omega⟩
  have pos : 2 ≤ k := by omega
  have big : d < variables k q := by
    have := Nat.mul_le_mul_left k (by omega : 1 ≤ q)
    rw [Nat.mul_one] at this
    unfold variables; omega
  refine ⟨_,_,_,big,eligible q pos,?_,tree k q k,ordinary k q,?_⟩
  · intro G r e proof out
    rw [literal_count k q (by omega)]
    exact Nat.lt_of_lt_of_le (close h a eq)
      (Nat.mul_le_mul_left _ (resolutions pos proof out))
  rw [literal_count k q (by omega),length_eq pos eq]
  have := tree_le k (by omega : 2 ≤ q) k
  omega

end Beavers.Projection
