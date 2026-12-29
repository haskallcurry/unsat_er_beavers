import Beavers.Three
import Beavers.GateSplit
import Beavers.ExactCycle

/-! Ordinary resolution on the same minimally unsatisfiable formulas.
Initial clauses are free. Every counted step is a resolution. -/
namespace Beavers
open Classical

/-- Choose one private assignment for every input clause. -/
theorem Eligible.packing {n m F} (e : Eligible n m F) : ∃ W, Packing F W ∧ W.length = m := by
  let v (C : Clause) := if c : C ∈ F then choose (e.essential _ c) else fun _ => false
  have good (C) (c : C ∈ F) (D) (d : D ∈ F) (ne : D ≠ C) : Sat (v C) D := by
    simpa [v,c] using choose_spec (e.essential C c) D d ne
  refine ⟨F.map v,List.pairwise_map.mpr ?_,by simp [e.size]⟩
  apply List.Pairwise.imp_of_mem _ e.distinct
  intro C D c d ne E f
  by_cases eq : E = D
  · subst E; exact Or.inl (good C c D d (Ne.symm ne))
  exact Or.inr (good D d E f eq)

namespace Resolution

abbrev Refutes (F : CNF) (k : Nat) := Prove F empty k

/-- The extension counter is zero throughout an ordinary refutation. -/
theorem refutes_iff {F k} : Refutes F k ↔
    ∃ G r, Derive F G r 0 ∧ empty ∈ G ∧ r ≤ k := by
  constructor
  · rintro ⟨G,r,C,d,c,t,u⟩
    have e : C = empty := funext fun l => propext ⟨t l,False.elim⟩
    exact ⟨G,r,d,e ▸ c,u⟩
  rintro ⟨G,r,d,c,u⟩
  exact ⟨G,r,empty,d,c,fun _ p => p,u⟩

def Uniform (n m k : Nat) := ∀ F, Eligible n m F → Refutes F k

private theorem complete (n m : Nat) : Uniform n m (2^n-1) := by
  intro F e
  simpa using tree e.unsat (Frame.start e.bound (fun _ => false))

noncomputable def B (n m : Nat) : Nat := choose (least_exists (P := Uniform n m) ⟨_,complete n m⟩)

theorem B_spec (n m) : Uniform n m (B n m) ∧ ∀ j, Uniform n m j → B n m ≤ j :=
  choose_spec (least_exists (P := Uniform n m) ⟨_,complete n m⟩)

def Minimum (F : CNF) (k : Nat) := Refutes F k ∧ ∀ j, Refutes F j → k ≤ j

theorem max_min (n m : Nat) (ok : feasible n m) :
    (∃ F, Eligible n m F ∧ Minimum F (B n m)) ∧
    ∀ F, Eligible n m F → ∃ k, Minimum F k ∧ k ≤ B n m := by
  obtain ⟨top,least⟩ := B_spec n m
  constructor
  · by_cases zero : B n m = 0
    · obtain ⟨F,e⟩ := eligible_exists ok
      exact ⟨_,e,top _ e,fun _ _ => by omega⟩
    obtain ⟨F,e,h⟩ : ∃ F, Eligible n m F ∧ ¬ Refutes F (B n m - 1) := by
      apply byContradiction
      intro no
      have := least (B n m - 1) (fun F e => byContradiction fun p => no ⟨F,e,p⟩)
      omega
    exact ⟨F,e,top F e,fun j p => Nat.le_of_not_gt fun l => h (p.mono (by omega))⟩
  · intro F e
    obtain ⟨k,p,t⟩ := least_exists (P := Refutes F) ⟨_,top F e⟩
    exact ⟨k,⟨p,t⟩,t _ (top F e)⟩

theorem er_le (n m) : Beavers.B n m ≤ B n m :=
  (Beavers.B_spec n m).2 _ fun F e => ((B_spec n m).1 F e).finish

theorem B_empty {n m} (h : ¬ feasible n m) : B n m = 0 :=
  Nat.eq_zero_of_le_zero ((B_spec n m).2 0 fun _ e => False.elim (h e.feasible))

theorem B_upper (n m) : B n m ≤ 2^n-1 := (B_spec n m).2 _ (complete n m)

theorem B_linear {n m k} (dim : k ≤ n) (len : m ≤ n + k + 1) :
    B n m ≤ 2^k * (n+1-k) - 1 := by
  apply (B_spec n m).2
  intro F e
  simpa using e.core.linear (k := k) (by simpa) (by simpa [e.size])

theorem B_deficiency (n m : Nat) : B n m ≤ deficiencyCost n m := by
  unfold deficiencyCost
  by_cases a : m-n-1 ≤ n
  · rw [Nat.min_eq_left a]
    exact B_linear a (by omega)
  simp [Nat.min_eq_right (Nat.le_of_not_ge a),B_upper]

theorem B_deficiency_three {n} (dim : 4 ≤ n) : B n (n+3) ≤ 4*n-7 := by
  apply (B_spec n (n+3)).2
  intro F e
  simpa using e.core.three (by simpa) (by simp [e.size])

theorem B_one (n) : B n (n+1) = n := by
  refine Nat.le_antisymm ?_ (Nat.le_trans (Nat.le_of_eq (Beavers.B_one n).symm) (er_le n (n+1)))
  apply (B_spec n _).2
  intro F e
  simpa using e.core.one (by simp [e.size])

theorem B_two {n : Nat} (h : 2 ≤ n) : B n (n+2) = 2*n-1 := by
  refine Nat.le_antisymm ?_ (Nat.le_trans (Nat.le_of_eq (Beavers.B_two h).symm) (er_le n (n+2)))
  apply (B_spec n _).2
  intro F e
  simpa using e.core.two (by simp [e.size])

/-- Below m+4 steps an introduction cannot improve the proof cost
of any minimally unsatisfiable m-clause formula. -/
theorem short_iff {n m F k} (e : Eligible n m F) (h : k < m+4) :
    Beavers.Refutes F k ↔ Refutes F k := by
  refine ⟨fun p => ?_,Prove.finish⟩
  obtain ⟨G,r,t,d,a,l⟩ := p
  exact (TreeGate.ordinary e.toHard d a (by rw [e.size]; omega)).mono (by omega)

/-- At most ten clauses allow one additional step in the comparison. -/
theorem short_ten_iff {n m F k} (e : Eligible n m F) (sm : m ≤ 10) (h : k < m+5) :
    Beavers.Refutes F k ↔ Refutes F k := by
  refine ⟨fun p => ?_,Prove.finish⟩
  obtain ⟨G,r,t,d,a,l⟩ := p
  exact (TreeGate.through_ten e.toHard d a (by rw [e.size]; omega) (by rwa [e.size])).mono l

/-- An ordinary upper bound of m+4 suffices for per-formula equality.
For up to ten clauses an upper bound of m+5 suffices. -/
theorem iff_of_upper {n m F k} (e : Eligible n m F)
    (bound : B n m ≤ m+4 ∨ m ≤ 10 ∧ B n m ≤ m+5) :
    Beavers.Refutes F k ↔ Refutes F k := by
  by_cases le : B n m ≤ k
  · exact ⟨fun _ => ((B_spec n m).1 F e).mono le,Prove.finish⟩
  rcases bound with h | ⟨sm,h⟩
  · exact short_iff e (by omega)
  exact short_ten_iff e sm (by omega)

theorem eq_of_short {n m} (h : Beavers.B n m < m+4) : Beavers.B n m = B n m := by
  refine Nat.le_antisymm (er_le n m) ((B_spec n m).2 _ fun F e => ?_)
  exact (short_iff e h).mp ((Beavers.B_spec n m).1 F e)

/-- If the maxima differ, ordinary resolution needs at least m+5
steps and even the ER maximum is at least m+4. -/
theorem gap {n m} (h : Beavers.B n m ≠ B n m) :
    m+4 ≤ Beavers.B n m ∧ m+5 ≤ B n m := by
  have := er_le n m
  have : m+4 ≤ Beavers.B n m := Nat.le_of_not_gt (fun t => h (eq_of_short t))
  omega

theorem gap_ten {n} (h : Beavers.B n 10 ≠ B n 10) : 15 ≤ Beavers.B n 10 ∧ 16 ≤ B n 10 := by
  have := er_le n 10
  have : 15 ≤ Beavers.B n 10 := by
    apply Nat.le_of_not_gt
    intro lt
    apply h
    exact Nat.le_antisymm (er_le n 10) ((B_spec n 10).2 _ fun F e =>
      (short_ten_iff e (by decide) lt).mp ((Beavers.B_spec n 10).1 F e))
  omega

end Resolution
end Beavers
