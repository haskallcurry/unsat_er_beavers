import Beavers.Number

/-! The auxiliary maximum over arbitrary unsatisfiable formulas with
at most n variables and at most m clauses. -/
namespace Beavers.Budget
open Classical

def Eligible (n m : Nat) (F : CNF) := Bounded F n ∧ F.length ≤ m ∧ Unsat F

def Uniform (n m k : Nat) := ∀ F, Eligible n m F → Refutes F k

private theorem uniform_exists (n m) : ∃ k, Uniform n m k :=
  ⟨2^n-1,fun _ e => complete e.1 e.2.2⟩

/-- Least uniform bound on the cost r+e. For positive m this is a maximum
of minima (see max_min). For m = 0 the empty family has value zero. -/
noncomputable def B (n m : Nat) : Nat := choose (least_exists (uniform_exists n m))

theorem B_spec (n m) : Uniform n m (B n m) ∧ ∀ j, Uniform n m j → B n m ≤ j :=
  choose_spec (least_exists (uniform_exists n m))

theorem max_min (n m : Nat) (pos : 0 < m) :
    (∃ F, Eligible n m F ∧ Minimum F (B n m)) ∧
    ∀ F, Eligible n m F → ∃ k, Minimum F k ∧ k ≤ B n m := by
  obtain ⟨top,least⟩ := B_spec n m
  constructor
  · by_cases zero : B n m = 0
    · have h := hard_one n
      have e : Eligible n m [empty] := ⟨h.bound,by simp; omega,h.unsat⟩
      exact ⟨_,e,top _ e,fun _ _ => by omega⟩
    · have ex : ∃ F, Eligible n m F ∧ ¬ Refutes F (B n m - 1) := by
        apply byContradiction
        intro no
        have := least (B n m - 1) (fun F e => byContradiction fun p => no ⟨F,e,p⟩)
        omega
      obtain ⟨F,e,h⟩ := ex
      exact ⟨F,e,top F e,fun j p => Nat.le_of_not_gt fun l => h (p.mono (by omega))⟩
  · intro F e
    obtain ⟨k,p,t⟩ := least_exists (P := Refutes F) ⟨_,top F e⟩
    exact ⟨k,⟨p,t⟩,t _ (top F e)⟩

theorem B_mono {n m n' m'} (a : n ≤ n') (b : m ≤ m') : B n m ≤ B n' m' := by
  apply (B_spec n m).2
  rintro F ⟨h,l,u⟩
  exact (B_spec n' m').1 F ⟨fun i p => Nat.lt_of_lt_of_le (h i p) a,Nat.le_trans l b,u⟩

theorem B_upper (n m) : B n m ≤ 2^n-1 :=
  (B_spec n m).2 _ (fun _ e => complete e.1 e.2.2)

theorem B_lower (n m) : min m (2^n) - 1 ≤ B n m := by
  by_cases z : m = 0
  · simp [z]
  have pos : 0 < 2^n := Nat.pow_pos (by decide)
  obtain ⟨F,h,l⟩ := hard_exists n (min m (2^n)) (by omega) (by omega)
  rw [← l]
  exact h.lower ((B_spec n m).1 F ⟨h.bound,by omega,h.unsat⟩)

theorem B_dense {n m} (h : 2^n ≤ m) : B n m = 2^n-1 := by
  have := B_lower n m
  have := B_upper n m
  omega

theorem B_small {n m} (h : m ≤ 4) : B n m = min m (2^n)-1 := by
  have cap : B n m ≤ m-1 := by
    apply (B_spec n m).2
    rintro F ⟨_,l,u⟩
    exact (Small.refute_small u (by omega)).mono (by omega)
  have := B_lower n m
  have := B_upper n m
  omega

theorem B_two_vars {n m} (h : n ≤ 2) : B n m = min m (2^n)-1 := by
  by_cases sm : m ≤ 4
  · exact B_small sm
  have pow : 2^n ≤ 4 := Nat.pow_le_pow_right (by decide) h
  rw [B_dense (by omega),Nat.min_eq_right (by omega)]

end Beavers.Budget

namespace Beavers

theorem B_le_budget (n m) : B n m ≤ Budget.B n m :=
  (B_spec n m).2 _ fun F e => (Budget.B_spec n m).1 F ⟨e.bound,Nat.le_of_eq e.size,e.unsat⟩

end Beavers
