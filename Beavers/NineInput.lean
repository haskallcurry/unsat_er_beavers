import Beavers.Certificate
import Beavers.Pairs

/-! A five-variable instance and the pairs that obstruct an essential
single extension. As in the certificate tables, the bits at 2i and
2i+1 encode the negative and positive literals respectively. -/
namespace Beavers.Certificate.Nine

def inputs : List Nat := [576, 650, 41, 164, 145, 22, 290, 325, 280]
def formula := inputs.map (decode 5)

def points : List (Nat × Nat) :=
  [(422,426), (341,357), (342,598), (346,602), (362,618),
   (361,617), (661,597), (666,682), (678,613)]

def pair (p : Nat × Nat) : Pairs.Pair := fun b => value (if b then p.2 else p.1)

theorem gate : GateWeight formula 9 := by
  change GateWeight formula (points.map pair).length
  apply Pairs.gate (by decide)
  · intro C c
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp c
    have test : ∀ i ∈ inputs, i < 1024 ∧
        (points.filter fun p => (p.1 &&& i == 0) || (p.2 &&& i == 0)).length ≤ 1 := by decide +kernel
    have valid_pts : ∀ p ∈ points, valid 5 p.1 ∧ valid 5 p.2 := by decide +kernel
    obtain ⟨b,t⟩ := test i m
    apply Nat.le_trans _ t
    have aux (P : List (Nat × Nat)) (u : ∀ p ∈ P, valid 5 p.1 ∧ valid 5 p.2) :
        Pairs.count (P.map pair) (decode 5 i) ≤
          (P.filter fun p => (p.1 &&& i == 0) || (p.2 &&& i == 0)).length := by
      induction P with
      | nil => simp [Pairs.count]
      | cons p P ih =>
        have a := ih (fun q x => u q (List.mem_cons_of_mem _ x))
        have rel : Pairs.Touch (decode 5 i) (pair p) → p.1 &&& i = 0 ∨ p.2 &&& i = 0 := by
          rintro ⟨v,n⟩
          have h := u p List.mem_cons_self
          cases v
          · exact Or.inl (Classical.byContradiction fun e => n (hit h.1 b e))
          · exact Or.inr (Classical.byContradiction fun e => n (hit h.2 b e))
        by_cases h : Pairs.Touch (decode 5 i) (pair p) <;>
          by_cases x : p.1 &&& i = 0 ∨ p.2 &&& i = 0 <;>
          simp [Pairs.count,h,x] at a rel ⊢ <;> omega
    exact aux _ valid_pts
  · intro x y
    have check : ∀ i ∈ List.range 5, ∀ j ∈ List.range 5, ∃ p ∈ points,
        (value p.1 i || value p.1 j) ≠ (value p.2 i || value p.2 j) := by decide +kernel
    have off {i} (a : 5 ≤ i) {p} (m : p ∈ points) (b : Bool) : pair p b i = false := by
      have bound : ∀ p ∈ points, p.1 < 1024 ∧ p.2 < 1024 := by decide
      have z := bound p m
      have le : 2^10 ≤ 2^(2*i+1) := Nat.pow_le_pow_right (by decide) (by omega)
      unfold pair value
      apply Nat.testBit_lt_two_pow
      split <;> omega
    by_cases a : x < 5
    · by_cases b : y < 5
      · obtain ⟨p,m,n⟩ := check x (List.mem_range.mpr a) y (List.mem_range.mpr b)
        exact Or.inl ⟨_,List.mem_map_of_mem m,n⟩
      obtain ⟨p,m,n⟩ := check x (List.mem_range.mpr a) x (List.mem_range.mpr a)
      refine Or.inl ⟨_,List.mem_map_of_mem m,?_⟩
      simp only [off (Nat.le_of_not_gt b) m,Bool.or_false]
      simpa [pair] using n
    by_cases b : y < 5
    · obtain ⟨p,m,n⟩ := check y (List.mem_range.mpr b) y (List.mem_range.mpr b)
      refine Or.inl ⟨_,List.mem_map_of_mem m,?_⟩
      simp only [off (Nat.le_of_not_gt a) m,Bool.false_or]
      simpa [pair] using n
    refine Or.inr ⟨false,?_⟩
    intro v r j
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp r
    simp [off (Nat.le_of_not_gt a) m,off (Nat.le_of_not_gt b) m]

theorem unsat : Unsat formula := by
  have t : ∀ a b c d e : Bool, ∃ x ∈ inputs, ∀ i ∈ List.range 5,
      x.testBit (index (i,[a,b,c,d,e][i]?.getD false)) = false := by decide +kernel
  intro v m
  obtain ⟨x,p,h⟩ := t (v 0) (v 1) (v 2) (v 3) (v 4)
  obtain ⟨⟨i,z⟩,⟨hi,q⟩,e⟩ := m (decode 5 x) (List.mem_map_of_mem p)
  change i < 5 at hi
  change v i = z at e
  subst z
  have eq : [v 0,v 1,v 2,v 3,v 4][i]?.getD false = v i := by
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | _+5 => omega
  have f := h i (List.mem_range.mpr hi)
  rw [eq] at f
  exact Bool.noConfusion (q.symm.trans f)

end Beavers.Certificate.Nine
