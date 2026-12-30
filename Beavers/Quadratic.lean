import Beavers.SimplexProof
import Beavers.Literals
import Beavers.Monotone
import Beavers.Restriction

/-! Quadratic ER cost as a function of either dimension, on the same
family of minimally unsatisfiable formulas. The formula itself has
quadratically many literal occurrences. -/
namespace Beavers
namespace Simplex

theorem literal_count (k : Nat) :
    literalCount (width k) (formula k) = 2^k * width k + 12*(width k-k) := by
  have full (a) (_ : a ∈ List.range (2^k)) : literalWidth (width k) (block k a) = width k := by
    let L := (List.range (width k)).map (fun i => (i,!(point k a i)))
    have eq : L.length = width k := by simp [L]
    apply Eq.trans _ eq
    refine literalWidth_eq (List.pairwise_map.mpr ?_) ?_ ?_
    · exact List.Pairwise.imp (fun ne e => ne (Prod.mk.inj e).1) List.nodup_range
    · intro l m
      obtain ⟨i,u,rfl⟩ := List.mem_map.mp m
      exact List.mem_range.mp u
    rintro ⟨i,b⟩
    simp [block,L]; grind
  have three (t) (m : t ∈ tests k) : literalWidth (width k) t.check = 3 := by
    have := (in_tests.mp m).2
    have := width_add t.level
    let L := [(t.index,!t.old),(width t.level,!t.bit),(2^t.level + t.index,t.old ^^ t.bit)]
    have nd : L.Nodup := by simp [L]; omega
    exact literalWidth_eq nd (test_bound m) (fun _ => Iff.rfl)
  have := size k
  simp only [formula,List.length_append,List.length_map,List.length_range,count] at this
  rw [formula,literalCount_append,literalCount_map full,literalCount_map three,List.length_range]
  omega

theorem count_le {k} (p : 0 < k) : count k ≤ 5*width k := by
  have := width_add k
  have := Nat.lt_two_pow_self (n := k)
  unfold count
  omega

/-- The factor 75 comes from m ≤ 5n and 3r = 2n² + n. -/
theorem quadratic {k} (p : 0 < k) {r} (q : Refutes (formula k) r) :
    2 * width k ^ 2 ≤ 3*r ∧ 2 * count k ^ 2 ≤ 75*r := by
  have := (minimum k).2 r q
  have := cost_eq k
  have t := Nat.mul_le_mul (count_le p) (count_le p)
  rw [Nat.mul_mul_mul_comm] at t
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at ‹3 * cost k = _›
  simp only [Nat.pow_two]
  omega

/-- No fixed multiple of either dimension bounds the cost. -/
theorem superlinear (c : Nat) :
    ∃ n m F, c < n ∧ Eligible n m F ∧ m ≤ 5*n ∧
      ∀ r, Refutes F r → c*n < r ∧ c*m < r := by
  let k := 8*c+1
  have big : 8*c < width k := by
    have := Nat.lt_two_pow_self (n := k)
    unfold width k at *
    omega
  have pos : 0 < k := by unfold k; omega
  refine ⟨_,_,_,by show c < width k; omega,eligible k,count_le pos,?_⟩
  intro r p
  have le := (quadratic pos p).1
  rw [Nat.pow_two] at le
  have m := Nat.mul_le_mul_left c (count_le pos)
  rw [Nat.mul_left_comm] at m
  have g := Nat.mul_le_mul_right (width k) big
  rw [Nat.succ_mul,Nat.mul_assoc] at g
  omega

end Simplex

/-- At every variable count with sufficient clause budget, transport
the largest fitting simplex example by adding one clause per variable. -/
theorem B_quadratic {n m} (pos : 0 < n) (lo : 5*n ≤ m) (hi : m ≤ 2^n) :
    n^2 ≤ 6 * B n m := by
  let k := (n+1).log2
  have u : 2^k ≤ n+1 := Nat.log2_self_le (by omega)
  have v : n+1 < 2^(k+1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at v
  have := Simplex.width_add k
  have p : 0 < k := by
    by_cases h : k = 0
    · rw [h] at v; simp at v; omega
    omega
  have w : Simplex.width k ≤ n := by omega
  have enough : 2^Simplex.width k + (n-Simplex.width k) ≤ 2^n := by
    have g (a b : Nat) (s : a ≤ b) : 2^a + (b-a) ≤ 2^b := by
      induction s with
      | refl => simp
      | @step x s ih =>
        rw [Nat.pow_succ]; have := Nat.two_pow_pos x; omega
    exact g _ _ w
  have ext := B_extend (Simplex.eligible k).feasible w (Nat.le_refl _) enough
  have z := B_mono_clauses (j := Simplex.count k + (n-Simplex.width k))
    (by have := Simplex.count_le p; omega) hi
  have d := B_simplex k
  have l := Simplex.cost_eq k
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at l
  have b : n ≤ 2*Simplex.width k := by omega
  have a := Nat.mul_le_mul b b
  rw [Nat.mul_mul_mul_comm] at a
  rw [Nat.pow_two]; omega

end Beavers
