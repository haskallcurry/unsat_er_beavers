import Beavers.Lower
import Beavers.Packing
import Beavers.Singular

/-! Exact dimensions for minimally unsatisfiable CNFs. Each input must
have its own private falsifying assignment and every variable must occur.
We use the least uniform cost bound to define the maximum of the minima. -/
namespace Beavers
open Classical

/-- All input variables are below n, and all n occur. The fields inherited
from Hard express unsatisfiability, distinct clauses and satisfiability
after removing any single clause. -/
structure Eligible (n m : Nat) (F : CNF) : Prop extends Hard F n where
  active : ∀ i, i < n → Uses F i
  size : F.length = m

theorem Eligible.core {F n m} (e : Eligible n m F) : Small.Core F empty (List.range n) := by
  refine ⟨Small.Problem.start e.unsat e.bound,?_,fun i a => e.active i (List.mem_range.mp a)⟩
  intro G g s
  apply e.distinct.length_le_of_subset
  intro C c
  obtain ⟨v,p⟩ := e.essential C c
  apply byContradiction
  intro h
  exact s.cover v (by simp [Sat,empty]) fun D d => p D (g d) (by rintro rfl; contradiction)

theorem Eligible.of_packing {F n m W}
    (b : Bounded F n) (all : ∀ i, i < n → Uses F i)
    (len : F.length = m) (u : Unsat F) (pk : Packing F W) (w : W.length = m) :
    Eligible n m F := by
  have v : Small.Core F empty (List.range n) := by
    refine ⟨Small.Problem.start u b,?_,fun i a => all i (List.mem_range.mp a)⟩
    intro G g s
    rw [len,← w]
    exact pk.size g fun z => s.cover z (by simp [Sat,empty])
  refine ⟨⟨b,u,v.nodup,?_⟩,all,len⟩
  intro C c
  apply byContradiction
  intro no
  have sub : F.erase C ⊆ F := List.erase_subset
  have unsat : Unsat (F.erase C) := by
    intro a model
    exact no ⟨a,fun D d ne => model D ((List.mem_erase_of_ne ne).mpr d)⟩
  have := v.minimal _ sub (Small.initial unsat)
  have := List.length_erase_of_mem c
  have := List.length_pos_of_mem c
  omega

/-- Add a new selector, using a minimal UNSAT instance on one side and
an exact-size instance on the other. The latter preserves all old variables. -/
theorem Eligible.join {n m k F H} (e : Eligible n m H) (h : Hard F n)
    (l : F.length = k) : Eligible (n+1) (m+k) (Beavers.join n F H) := by
  refine ⟨h.join e.toHard,?_,by simp [Beavers.join,l,e.size,Nat.add_comm]⟩
  intro i hi
  by_cases a : i < n
  · obtain ⟨C,c,b,p⟩ := e.active _ a
    exact ⟨add (n,false) C,List.mem_append_right _ (List.mem_map_of_mem c),b,Or.inr p⟩
  have pos := e.core.toState.pos
  obtain ⟨C,c⟩ := List.exists_mem_of_length_pos pos
  have : i = n := by omega
  subst i
  exact ⟨add (n,false) C,List.mem_append_right _ (List.mem_map_of_mem c),false,Or.inl rfl⟩

def feasible (n m : Nat) : Bool := n < m && m ≤ 2^n

theorem Eligible.feasible {F n m} (e : Eligible n m F) : Beavers.feasible n m := by
  have a := e.core.tarsi
  rw [List.length_range,e.size] at a
  have h := e.toHard.lower (complete e.bound e.unsat)
  rw [e.size] at h
  have := Nat.two_pow_pos n
  simp [Beavers.feasible,a]; omega

theorem eligible_exists {n m : Nat} (ok : feasible n m) : ∃ F, Eligible n m F := by
  simp [feasible] at ok
  induction n generalizing m with
  | zero =>
    simp at ok
    exact ⟨_,hard_one 0,by simp,by simp; omega⟩
  | succ n ih =>
    rw [Nat.pow_succ] at ok
    have pow : n < 2^n := Nat.lt_two_pow_self
    let j := min (2^n) (m-1)
    obtain ⟨H,h⟩ := ih (m := j) (by unfold j; omega)
    obtain ⟨F,f,l⟩ := hard_exists n (m-j) (by unfold j; omega) (by unfold j; omega)
    rw [show m = j+(m-j) by unfold j; omega]
    exact ⟨_,h.join f l⟩

/-- The blank-cell test used in the table characterizes the empty family. -/
theorem feasible_iff (n m) : feasible n m ↔ ∃ F, Eligible n m F :=
  ⟨eligible_exists,fun ⟨_,e⟩ => e.feasible⟩

theorem least_exists {P : Nat → Prop} (ex : ∃ k, P k) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  obtain ⟨k,h⟩ := ex
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases sm : ∃ j, j < k ∧ P j
    · obtain ⟨j,l,p⟩ := sm
      exact ih j l p
    · exact ⟨k,h,fun j p => Nat.le_of_not_gt (fun l => sm ⟨j,l,p⟩)⟩

def Uniform (n m k : Nat) := ∀ F, Eligible n m F → Refutes F k

private theorem uniform_exists (n m) : ∃ k, Uniform n m k :=
  ⟨2^n-1,fun _ e => complete e.bound e.unsat⟩

/-- The ER beaver for exactly n active variables and m clauses, among
minimally unsatisfiable CNFs. The empty family has value zero. -/
noncomputable def B (n m : Nat) : Nat := choose (least_exists (uniform_exists n m))

theorem B_spec (n m) : Uniform n m (B n m) ∧ ∀ j, Uniform n m j → B n m ≤ j :=
  choose_spec (least_exists (uniform_exists n m))

theorem Refutes.mono {F j k} (h : Refutes F j) (le : j ≤ k) : Refutes F k := by
  obtain ⟨G,r,e,d,a,t⟩ := h
  exact ⟨G,r,e,d,a,Nat.le_trans t le⟩

def Minimum (F : CNF) (k : Nat) := Refutes F k ∧ ∀ j, Refutes F j → k ≤ j

theorem max_min (n m : Nat) (ok : feasible n m) :
    (∃ F, Eligible n m F ∧ Minimum F (B n m)) ∧
    ∀ F, Eligible n m F → ∃ k, Minimum F k ∧ k ≤ B n m := by
  obtain ⟨top,least⟩ := B_spec n m
  constructor
  · by_cases zero : B n m = 0
    · obtain ⟨F,e⟩ := eligible_exists ok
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

theorem B_empty {n m} (h : ¬ feasible n m) : B n m = 0 :=
  Nat.eq_zero_of_le_zero ((B_spec n m).2 0 fun _ e => False.elim (h e.feasible))

theorem B_lower {n m} (ok : feasible n m) : m-1 ≤ B n m := by
  obtain ⟨F,e⟩ := eligible_exists ok
  have t := e.toHard.lower ((B_spec n m).1 F e)
  rwa [e.size] at t

theorem B_upper (n m) : B n m ≤ 2^n-1 :=
  (B_spec n m).2 _ (fun _ e => complete e.bound e.unsat)

/-- A linear upper bound at each fixed deficiency. Taking k = m-n-1
gives n, 2n-1, 4n-5 and 8n-17 at deficiencies one through four. -/
theorem B_linear {n m k} (dim : k ≤ n) (len : m ≤ n + k + 1) :
    B n m ≤ 2^k * (n+1-k) - 1 := by
  apply (B_spec n m).2
  intro F e
  simpa using (e.core.linear (k := k) (by simpa) (by simpa [e.size])).finish

def deficiencyCost (n m : Nat) :=
  let k := min (m-n-1) n
  2^k * (n+1-k) - 1

theorem B_deficiency (n m : Nat) : B n m ≤ deficiencyCost n m := by
  unfold deficiencyCost
  by_cases a : m-n-1 ≤ n
  · rw [Nat.min_eq_left a]
    exact B_linear a (by omega)
  · simp [Nat.min_eq_right (Nat.le_of_not_ge a),B_upper]

theorem B_one (n) : B n (n+1) = n := by
  have h := B_lower (n := n) (m := n+1) (by simp [feasible]; exact Nat.lt_two_pow_self)
  apply Nat.le_antisymm _ (by omega)
  apply (B_spec n (n+1)).2
  intro F e
  simpa using (e.core.one (by simp [e.size])).finish

end Beavers
