import Beavers.BudgetBounds
import Beavers.TwinCycle
import Beavers.FourNine
import Beavers.FourTen
import Beavers.FiveEight
import Beavers.FiveTen
import Beavers.SixTen
import Beavers.SevenTen
import Beavers.CoreProfile
import Beavers.SixNine
import Beavers.Monotone
import Beavers.Quadratic

/-! Computable bounds for the exact dimensions. Lower bounds may be
transported only by constructions which use the required number of
additional variables and clauses. -/
namespace Beavers

def witnessBound (v c cost n m : Nat) :=
  let k := min (m-c) (2^n-2^v)
  if v ≤ n ∧ c ≤ m ∧ n-v ≤ k ∧ m ≤ 2^n then cost+k else 0

theorem witnessBound_le {v c cost} (ok : feasible v c) (t : cost ≤ B v c) (n m) :
    witnessBound v c cost n m ≤ B n m := by
  simp only [witnessBound]
  split
  · rename_i h
    obtain ⟨le,len,lo,room⟩ := h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) le
    have e := B_extend ok le lo (by omega)
    exact Nat.le_trans (Nat.add_le_add_right t _)
      (Nat.le_trans e (B_mono_clauses (by omega) room))
  · exact Nat.zero_le _

def cycleBound (n m v : Nat) :=
  if 2 ≤ v then witnessBound v (v+2) (2*v-1) n m else 0

theorem cycleBound_le (n m v) : cycleBound n m v ≤ B n m := by
  unfold cycleBound
  split
  · rename_i h
    have ok : feasible v (v+2) := by
      match v with
      | 0 => omega
      | v+1 => exact (Cycle.eligible (n := v) (by omega)).feasible
    exact witnessBound_le ok (Nat.le_of_eq (B_two h).symm) n m
  · exact Nat.zero_le _

def twinBound (n m v : Nat) :=
  if 4 ≤ v then witnessBound v (v+4) (2*v + 2*(v/2) - 3) n m else 0

theorem twinBound_le (n m v : Nat) : twinBound n m v ≤ B n m := by
  unfold twinBound
  split
  · rename_i h
    have ok := (TwinCycle.eligible (n := v) (k := v/2) (by omega) (by omega)).feasible
    exact witnessBound_le ok (B_twin_cycle h) n m
  · exact Nat.zero_le _

/-- A concrete lower bound at exact dimensions, together with the
proof which justifies using it anywhere in the table. -/
structure Witness where
  vars : Nat
  clauses : Nat
  cost : Nat
  ok : feasible vars clauses
  proof : cost ≤ B vars clauses

def witnesses : List Witness :=
  [⟨4,7,8,by decide,Certificate.Seven.lower⟩,
   ⟨4,8,11,by decide,Certificate.Eight.lower⟩,
   ⟨4,9,11,by decide,Certificate.FourNine.lower⟩,
   ⟨4,10,11,by decide,Certificate.FourTen.lower⟩,
   ⟨5,8,10,by decide,Certificate.FiveEight.lower⟩,
   ⟨5,9,13,by decide,Certificate.Nine.lower⟩,
   ⟨6,9,13,by decide,Certificate.SixNine.lower⟩,
   ⟨5,10,15,by decide,Certificate.FiveTen.lower⟩,
   ⟨6,10,16,by decide,Certificate.SixTen.lower⟩,
   ⟨7,10,15,by decide,Certificate.SevenTen.lower⟩]

def initialBound (n m : Nat) :=
  (witnesses.map fun w => witnessBound w.vars w.clauses w.cost n m).foldr max (m-1)

theorem initialBound_le {n m} (ok : feasible n m) : initialBound n m ≤ B n m := by
  unfold initialBound
  generalize witnesses = W
  induction W with
  | nil => exact B_lower ok
  | cons w W ih =>
    exact Nat.max_le.mpr ⟨witnessBound_le w.ok w.proof n m,ih⟩

/-- Try all simplex dimensions that fit. The closed form avoids
constructing the input formula or summing its charges. -/
def simplexBound (n m : Nat) :=
  ((List.range ((n+1).log2+1)).map fun k =>
    let v := Simplex.width k
    witnessBound v (Simplex.count k) (v*(2*v+1)/3) n m).foldr max 0

theorem simplexBound_le (n m : Nat) : simplexBound n m ≤ B n m := by
  unfold simplexBound
  generalize List.range ((n+1).log2+1) = L
  induction L with
  | nil => exact Nat.zero_le _
  | cons k L ih =>
    have t := B_simplex k
    rw [Simplex.closed] at t
    exact Nat.max_le.mpr ⟨witnessBound_le (Simplex.eligible k).feasible t n m,ih⟩

def lower (n m : Nat) : Nat :=
  if feasible n m then
    ((List.range (n+1)).map fun v => max (cycleBound n m v) (twinBound n m v)).foldr max
      (max (initialBound n m) (simplexBound n m))
  else 0

theorem B_deficiency_three {n} (dim : 4 ≤ n) : B n (n+3) ≤ 4*n-7 :=
  Nat.le_trans (Resolution.er_le _ _) (Resolution.B_deficiency_three dim)

def upper (n m : Nat) :=
  if feasible n m then
    if m = n+1 then n else if m = n+2 then 2*n-1
    else if n ≤ Small.tableVariables ∧ m ≤ Small.tableClauses then
      (Small.CoreStep.row n).exactSize m
    else if 4 ≤ n ∧ m = n+3 then 4*n-7
    else min (deficiencyCost n m) (Budget.upper n m)
  else 0

theorem lower_le (n m) : lower n m ≤ B n m := by
  by_cases ok : feasible n m
  · simp only [lower,ok,↓reduceIte]
    suffices aux : ∀ L : List Nat, (L.map fun v => max (cycleBound n m v) (twinBound n m v)).foldr max
        (max (initialBound n m) (simplexBound n m)) ≤ B n m
      from aux _
    intro L
    induction L with
    | nil => exact Nat.max_le.mpr ⟨initialBound_le ok,simplexBound_le n m⟩
    | cons t L ih =>
      simp only [List.map_cons,List.foldr_cons]
      exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨cycleBound_le n m t,twinBound_le n m t⟩,ih⟩
  simp [lower,ok]

/-- Every computed upper bound permits an ordinary refutation
with zero introductions for each eligible input. -/
theorem Resolution.le_upper (n m) : Resolution.B n m ≤ upper n m := by
  by_cases ok : feasible n m
  · simp only [upper,ok,↓reduceIte]
    split
    · subst m; exact Nat.le_of_eq (Resolution.B_one n)
    rename_i one
    split
    · subst m
      have h : 2 ≤ n := by
        match n with
        | 0 | 1 => contradiction
        | _+2 => omega
      exact Nat.le_of_eq (Resolution.B_two h)
    rename_i two
    split
    · rename_i h
      obtain ⟨hn,hm⟩ := h
      apply (Resolution.B_spec n m).2
      intro F e
      exact Small.CoreStep.upper hn hm e.core List.length_range e.size
    split
    · rename_i h
      rw [h.2]; exact Resolution.B_deficiency_three h.1
    apply Nat.le_min.mpr
    refine ⟨Resolution.B_deficiency n m,?_⟩
    have big : ¬ (4 ≤ m ∧ m-2 ≤ n) := by simp [feasible] at ok; omega
    simp only [Budget.upper,big,↓reduceIte]
    apply (Resolution.B_spec n m).2
    intro F e
    exact Small.profile_ok n m e.core.toProblem (List.Subset.refl _)
      List.length_range (Nat.le_of_eq e.size)
  simp [upper,ok,Resolution.B_empty ok]

/-- The same interval contains both maxima, even outside the table. -/
theorem common_bounds (n m) :
    lower n m ≤ B n m ∧ B n m ≤ Resolution.B n m ∧ Resolution.B n m ≤ upper n m :=
  ⟨lower_le n m,Resolution.er_le n m,Resolution.le_upper n m⟩

theorem bounds (n m) : lower n m ≤ B n m ∧ B n m ≤ upper n m :=
  ⟨lower_le n m,Nat.le_trans (Resolution.er_le n m) (Resolution.le_upper n m)⟩

theorem Resolution.bounds (n m) : lower n m ≤ Resolution.B n m ∧ Resolution.B n m ≤ upper n m :=
  ⟨Nat.le_trans (lower_le n m) (Resolution.er_le n m),Resolution.le_upper n m⟩

theorem Resolution.exact_of_bounds {n m a : Nat} (h : lower n m = a ∧ upper n m = a) :
    Resolution.B n m = a := by
  have := Resolution.bounds n m
  omega

theorem exact_of_bounds {n m a : Nat} (h : lower n m = a ∧ upper n m = a) : B n m = a := by
  have := bounds n m
  omega

theorem B_near {n m} (ok : feasible n m) (h : 2^n ≤ m+2) : B n m = m-1 := by
  have a := B_le_budget n m
  rw [Budget.B_near h] at a
  exact Nat.le_antisymm (by omega) (B_lower ok)

theorem B_three (m) : B 3 m = if feasible 3 m then (if m = 5 then 5 else m-1) else 0 := by
  by_cases ok : feasible 3 m
  · simp only [ok,↓reduceIte]
    simp [feasible] at ok
    match m with
    | 4 => exact B_one 3
    | 5 => exact B_two (by decide : 2 ≤ 3)
    | 6 | 7 | 8 => exact exact_of_bounds (a := _) (by decide)
    | 0 | 1 | 2 | 3 | _+9 => omega
  · simp [ok,B_empty ok]

def fourValue (m : Nat) :=
  if feasible 4 m then
    if m = 5 then 4 else if m ≤ 7 then m+1 else if m ≤ 11 then 11
    else if m ≤ 13 then m else m-1
  else 0

theorem B_four (m) : B 4 m = fourValue m := by
  by_cases sm : m ≤ 16
  · have eq : ∀ j ∈ List.range 17, lower 4 j = fourValue j ∧ upper 4 j = fourValue j :=
      by decide +kernel
    exact exact_of_bounds (eq m (List.mem_range.mpr (by omega)))
  have no : ¬ feasible 4 m := by simp [feasible]; omega
  simp [B_empty no,fourValue,no]

theorem B_four_plateau {m} (lo : 8 ≤ m) (hi : m ≤ 11) : B 4 m = 11 := by
  rw [B_four]
  simp [fourValue,feasible,show 4 < m by omega,show m ≤ 16 by omega,
    show m ≠ 5 by omega,show ¬m ≤ 7 by omega,hi]

theorem B_five_eight : B 5 8 = 10 := exact_of_bounds (by decide)

theorem B_five_nine : B 5 9 = 13 := exact_of_bounds (by decide)

theorem B_five_ten : B 5 10 = 15 := exact_of_bounds (by decide)

theorem B_six_ten : B 6 10 = 16 := exact_of_bounds (by decide)

theorem Resolution.B_six_ten : Resolution.B 6 10 = 16 :=
  Resolution.exact_of_bounds (by decide)

namespace Certificate.SixTen

theorem ordinary_minimum : Resolution.Minimum formula 16 :=
  ⟨(Resolution.B_six_ten ▸ (Resolution.B_spec 6 10).1 _ instance_ok),fun _ p => cost p.finish⟩

theorem minimum : Minimum formula 16 :=
  ⟨ordinary_minimum.1.finish,fun _ => cost⟩

end Certificate.SixTen

theorem B_seven_ten : B 7 10 = 15 := exact_of_bounds (by decide)

theorem B_six_nine : B 6 9 = 13 := exact_of_bounds (by decide)

theorem B_nine_upper (n) : B n 9 ≤ 13 := by
  apply (B_spec n 9).2
  intro F e
  exact (Small.nine e.core.toProblem (List.Subset.refl _) (Nat.le_of_eq e.size)).finish

theorem B_nine_plateau {n} (lo : 5 ≤ n) (hi : n ≤ 7) : B n 9 = 13 := by
  rcases (show n = 5 ∨ n = 6 ∨ n = 7 by omega) with rfl | rfl | rfl
  · exact B_five_nine
  · exact B_six_nine
  · exact B_two (by decide)

theorem B_clauses (n m) : B n m ≤ Small.cap m :=
  Nat.le_trans (B_le_budget n m) (Budget.B_clauses n m)

theorem B_small {n m} (ok : feasible n m) (h : m ≤ 4) : B n m = m-1 := by
  have t := B_le_budget n m
  rw [Budget.B_small h] at t
  exact Nat.le_antisymm (by omega) (B_lower ok)

private theorem from_three {n m} (lo : n+2 ≤ m) (hi : m+3 ≤ 2^n) (hn : 3 ≤ n) :
    m ≤ B n m := by
  have t := B_extend (n := 3) (m := 5) (k := m-5) (by decide) hn (by omega) (by omega)
  rw [B_two (by decide : 2 ≤ 3),show 5+(m-5) = m by omega] at t
  omega

private theorem room {n} (hn : 4 ≤ n) : n+7 ≤ 2^n := by
  induction hn with
  | refl => decide
  | step h ih => rw [Nat.pow_succ]; omega

theorem B_minus_three {n} (h : 3 ≤ n) : B n (2^n-3) = 2^n-3 := by
  have t := B_le_budget n (2^n-3)
  rw [Budget.B_minus_three h] at t
  by_cases a : n = 3
  · subst n; exact B_two (by decide : 2 ≤ 3)
  have := room (n := n) (by omega)
  exact Nat.le_antisymm t (from_three (by omega) (by omega) h)

theorem B_minus_four {n} (h : 4 ≤ n) : B n (2^n-4) = 2^n-4 := by
  have t := B_le_budget n (2^n-4)
  rw [Budget.B_minus_four h] at t
  have := room h
  exact Nat.le_antisymm t (from_three (by omega) (by omega) (by omega))

theorem B_minus_five {n} (h : 4 ≤ n) : B n (2^n-5) = 2^n-5 := by
  have t := B_le_budget n (2^n-5)
  rw [Budget.B_minus_five h] at t
  have := room h
  exact Nat.le_antisymm t (from_three (by omega) (by omega) (by omega))

namespace Resolution

/-- A collapsed interval certifies equality of the two maxima. -/
theorem eq_of_bounds {n m} (h : lower n m = upper n m) : Beavers.B n m = B n m := by
  have := common_bounds n m
  omega

set_option maxHeartbeats 6000000 in
private theorem small_table : ∀ n ∈ List.range 10, ∀ m ∈ List.range 17,
    (n ≤ 4 ∨ m ≤ 10 → lower n m = upper n m) ∧
    (n ≤ 4 ∨ m ≤ 9 → upper n m ≤ m+4) := by decide +kernel

private theorem small_size {n m} (ok : feasible n m) (h : n ≤ 4 ∨ m ≤ 10) :
    n ∈ List.range 10 ∧ m ∈ List.range 17 := by
  simp only [feasible,Bool.and_eq_true,decide_eq_true_eq] at ok
  have : n ≤ 4 → 2^n ≤ 16 := fun le => Nat.pow_le_pow_right (by decide : 0 < 2) le
  simp only [List.mem_range]
  omega

/-- Equality of the maxima up to ten clauses, or up to four variables. -/
theorem eq_small {n m} (h : n ≤ 4 ∨ m ≤ 10) : Beavers.B n m = B n m := by
  by_cases ok : feasible n m
  · obtain ⟨a,b⟩ := small_size ok h
    exact eq_of_bounds ((small_table n a m b).1 h)
  rw [Beavers.B_empty ok,B_empty ok]

/-- At these sizes the two systems even agree on the minimum for
each individual formula, at every step budget. -/
theorem small_iff {n m F k} (e : Eligible n m F) (h : n ≤ 4 ∨ m ≤ 9) :
    Beavers.Refutes F k ↔ Refutes F k := by
  obtain ⟨a,b⟩ := small_size e.feasible (by omega)
  exact iff_of_upper e (Or.inl (Nat.le_trans (le_upper n m) ((small_table n a m b).2 h)))

/-- At ten clauses only the six-variable column could have a strict
improvement from introductions. -/
theorem ten_iff {n F k} (e : Eligible n 10 F) (h : n ≠ 6) :
    Beavers.Refutes F k ↔ Refutes F k := by
  have ok := e.feasible
  simp [feasible] at ok
  have : ∀ i ∈ List.range 10, i ≠ 6 → upper i 10 ≤ 15 := by decide +kernel
  exact iff_of_upper e (Or.inr ⟨by decide,Nat.le_trans (le_upper n 10)
    (this n (List.mem_range.mpr ok.1) h)⟩)

theorem B_clauses (n m) : B n m ≤ Small.cap m := by
  apply (B_spec n m).2
  intro F e
  exact Small.by_clauses m e.core.toState (List.Subset.refl _) (Nat.le_of_eq e.size)

theorem B_nine_upper (n) : B n 9 ≤ 13 := by
  rw [← eq_small (Or.inr (by decide))]
  exact Beavers.B_nine_upper n

theorem B_ten_upper (n) : B n 10 ≤ 16 := by
  by_cases ok : feasible n 10
  · have t : ∀ i ∈ List.range 10, upper i 10 ≤ 16 := by decide +kernel
    simp [feasible] at ok
    exact Nat.le_trans (le_upper n 10) (t n (List.mem_range.mpr ok.1))
  rw [B_empty ok]
  decide

end Resolution

theorem B_ten_upper (n) : B n 10 ≤ 16 :=
  Nat.le_trans (Resolution.er_le n 10) (Resolution.B_ten_upper n)

end Beavers
