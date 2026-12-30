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
    (check : ∀ i ∈ List.range (N+1), ∀ j ∈ List.range (N+1), ∀ b c,
      Pairs.Split (points.map pair) (fun v => litVal v (i,b) || litVal v (j,c)))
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
    have clip (l : Lit) {p} (m : p ∈ points) (b : Bool) :
        litVal (pair p b) (min l.1 N,l.2) = litVal (pair p b) l := by
      by_cases h : l.1 ≤ N
      · simp [Nat.min_eq_left h]
      have a : N ≤ l.1 := by omega
      simp [litVal,Nat.min_eq_right a,off a m,off (Nat.le_refl _) m]
    rcases check (min x.1 N) (List.mem_range.mpr (by omega)) (min y.1 N)
        (List.mem_range.mpr (by omega)) x.2 y.2 with ⟨q,m,n⟩ | ⟨b,h⟩
    · obtain ⟨p,w,rfl⟩ := List.mem_map.mp m
      exact Or.inl ⟨_,List.mem_map_of_mem w,by simpa only [clip x w,clip y w] using n⟩
    refine Or.inr ⟨b,?_⟩
    intro q m d
    obtain ⟨p,w,rfl⟩ := List.mem_map.mp m
    simpa only [clip x w,clip y w] using h _ (List.mem_map_of_mem w) d

end Beavers.Certificate
