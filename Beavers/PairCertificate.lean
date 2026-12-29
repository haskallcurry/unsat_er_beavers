import Beavers.Certificate
import Beavers.Pairs

/-! A finite check for `GateWeight`. Above the original variable
range both assignments in each pair are extended by zeros. -/
namespace Beavers.Certificate

def pair (p : Nat × Nat) : Pairs.Pair := fun b => value (if b then p.2 else p.1)

theorem gate_of_pairs {N} {inputs : List Nat} {points : List (Nat × Nat)}
    (two : 2 ≤ points.length)
    (test : ∀ i ∈ inputs, i < 2^(2*N) ∧
        (points.filter fun p => (p.1 &&& i == 0) || (p.2 &&& i == 0)).length ≤ 1)
    (valid_pts : ∀ p ∈ points, valid N p.1 ∧ valid N p.2)
    (check : ∀ i ∈ List.range N, ∀ j ∈ List.range N, ∃ p ∈ points,
        (value p.1 i || value p.1 j) ≠ (value p.2 i || value p.2 j))
    (bound : ∀ p ∈ points, p.1 < 2^(2*N) ∧ p.2 < 2^(2*N)) :
    GateWeight (inputs.map (decode N)) points.length := by
  rw [← List.length_map (f := pair) (as := points)]
  apply Pairs.gate (by simpa using two)
  · intro C c
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp c
    obtain ⟨b,t⟩ := test i m
    apply Nat.le_trans _ t
    have aux (P : List (Nat × Nat)) (u : ∀ p ∈ P, valid N p.1 ∧ valid N p.2) :
        Pairs.count (P.map pair) (decode N i) ≤
          (P.filter fun p => (p.1 &&& i == 0) || (p.2 &&& i == 0)).length := by
      induction P with
      | nil => simp [Pairs.count]
      | cons p P ih =>
        have a := ih (fun q x => u q (List.mem_cons_of_mem _ x))
        have rel : Pairs.Touch (decode N i) (pair p) → p.1 &&& i = 0 ∨ p.2 &&& i = 0 := by
          rintro ⟨v,n⟩
          have h := u p List.mem_cons_self
          cases v
          · exact Or.inl (Classical.byContradiction fun e => n (hit h.1 b e))
          · exact Or.inr (Classical.byContradiction fun e => n (hit h.2 b e))
        by_cases h : Pairs.Touch (decode N i) (pair p) <;>
          by_cases x : p.1 &&& i = 0 ∨ p.2 &&& i = 0 <;>
          simp [Pairs.count,h,x] at a rel ⊢ <;> omega
    exact aux _ valid_pts
  · intro x y
    have off {i} (a : N ≤ i) {p} (m : p ∈ points) (b : Bool) : pair p b i = false := by
      have z := bound p m
      have le : 2^(2*N) ≤ 2^(2*i+1) := Nat.pow_le_pow_right (by decide) (by omega)
      unfold pair value
      apply Nat.testBit_lt_two_pow
      split <;> omega
    by_cases a : x < N
    · by_cases b : y < N
      · obtain ⟨p,m,n⟩ := check x (List.mem_range.mpr a) y (List.mem_range.mpr b)
        exact Or.inl ⟨_,List.mem_map_of_mem m,n⟩
      obtain ⟨p,m,n⟩ := check x (List.mem_range.mpr a) x (List.mem_range.mpr a)
      refine Or.inl ⟨_,List.mem_map_of_mem m,?_⟩
      simp only [off (Nat.le_of_not_gt b) m,Bool.or_false]
      simpa [pair] using n
    by_cases b : y < N
    · obtain ⟨p,m,n⟩ := check y (List.mem_range.mpr b) y (List.mem_range.mpr b)
      refine Or.inl ⟨_,List.mem_map_of_mem m,?_⟩
      simp only [off (Nat.le_of_not_gt a) m,Bool.false_or]
      simpa [pair] using n
    refine Or.inr ⟨false,?_⟩
    intro v r j
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp r
    simp [off (Nat.le_of_not_gt a) m,off (Nat.le_of_not_gt b) m]

end Beavers.Certificate
