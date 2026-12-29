import Beavers.Domination
import Beavers.Profile
import Beavers.Eight
import Beavers.Nine
import Beavers.Seven
import Beavers.Restriction

namespace Beavers.Budget

theorem B_clauses (n m) : B n m ≤ Small.cap m := by
  apply (B_spec n m).2
  rintro F ⟨_,l,u⟩
  exact (Small.by_clauses m (Small.initial u) (List.Subset.refl _) l).finish

theorem B_below {n m} (h : m < 2^n) : B n m ≤ 2^n-2 := by
  apply (B_spec n m).2
  rintro F ⟨b,l,u⟩
  exact (Near.one b u (by omega)).finish

theorem B_below_two {n m} (h : m+1 < 2^n) : B n m ≤ 2^n-3 := by
  apply (B_spec n m).2
  rintro F ⟨b,l,u⟩
  exact (Near.two_of_length b u (by omega)).finish

theorem B_below_four {n m} (h : m+3 < 2^n) : B n m ≤ 2^n-4 := by
  apply (B_spec n m).2
  rintro F ⟨b,l,u⟩
  exact (Near.three_of_length b u (by omega)).finish

theorem B_minus_four {n} (h : 4 ≤ n) : B n (2^n-4) = 2^n-4 := by
  have p : 16 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have u := B_below_four (n := n) (m := 2^n-4) (by omega)
  have l := B_extend (n := 3) (N := n) (m := 5) (k := 2^n-9) (by decide) (by omega) (by omega)
  rw [show 5+(2^n-9) = 2^n-4 by omega] at l
  have a := Cycle.budget_lower (n := 3) (m := 5) (t := 2) (by decide) (by decide)
  omega

theorem B_below_five {n m} (h : m+4 < 2^n) : B n m ≤ 2^n-5 := by
  apply (B_spec n m).2
  rintro F ⟨b,l,u⟩
  exact (Near.four_of_length b u (by omega)).finish

theorem B_minus_five {n} (h : 4 ≤ n) : B n (2^n-5) = 2^n-5 := by
  have p : 16 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have u := B_below_five (n := n) (m := 2^n-5) (by omega)
  have l := B_extend (n := 3) (N := n) (m := 5) (k := 2^n-10) (by decide) (by omega) (by omega)
  rw [show 5+(2^n-10) = 2^n-5 by omega] at l
  have a := Cycle.budget_lower (n := 3) (m := 5) (t := 2) (by decide) (by decide)
  omega

theorem B_five {n} (h : 3 ≤ n) : B n 5 = 5 :=
  Nat.le_antisymm (B_clauses n 5) (Cycle.budget_lower (t := 2) h (by decide))

theorem B_six {n} (h : 4 ≤ n) : B n 6 = 7 :=
  Nat.le_antisymm (B_clauses n 6) (Cycle.budget_lower (t := 3) h (by decide))

theorem B_seven {n} (h : 5 ≤ n) : B n 7 = 9 := by
  apply Nat.le_antisymm _ (Cycle.budget_lower (t := 4) h (by decide))
  apply (B_spec n 7).2
  rintro F ⟨_,l,u⟩
  exact (Small.seven (Small.initial u) (List.Subset.refl _) l).finish

theorem B_eight {n} (h : 4 ≤ n) : B n 8 = 11 := by
  apply Nat.le_antisymm _ (Nat.le_trans (Nat.le_trans Certificate.Eight.lower (B_le_budget 4 8)) (B_mono h (Nat.le_refl _)))
  apply (B_spec n 8).2
  rintro F ⟨b,l,u⟩
  exact (Small.eight (Small.Problem.start u b) (List.Subset.refl _) l).finish

theorem B_nine {n} (h : 5 ≤ n) : B n 9 = 13 := by
  apply Nat.le_antisymm _
    (Nat.le_trans (Nat.le_trans Certificate.Nine.lower (B_le_budget 5 9)) (B_mono h (Nat.le_refl _)))
  apply (B_spec n 9).2
  rintro F ⟨b,l,u⟩
  exact (Small.nine (Small.Problem.start u b) (List.Subset.refl _) l).finish

theorem B_near {n m} (h : 2^n ≤ m+2) : B n m = min m (2^n)-1 := by
  have := B_lower n m
  by_cases d : 2^n ≤ m
  · rw [B_dense d]; omega
  by_cases a : m+1 < 2^n
  · have := B_below_two a; omega
  · have := B_below (show m < 2^n by omega); omega

theorem B_minus_three {n} (h : 3 ≤ n) : B n (2^n-3) = 2^n-3 := by
  have p : 8 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have u := B_below_two (n := n) (m := 2^n-3) (by omega)
  have l := B_extend (n := 3) (m := 5) (k := 2^n-8) (by decide) h (by omega)
  rw [B_five (by decide),show 5+(2^n-8) = 2^n-3 by omega] at l
  omega

theorem B_three (m) : B 3 m = if m = 5 then 5 else min m 8 - 1 := by
  split
  · subst m; exact B_five (by decide)
  · by_cases s : m ≤ 4
    · exact B_small s
    · exact B_near (by omega)

/-- Use a cycle on t+1 variables, then lift with as many extra clauses
as the remaining variables and clause budget allow. -/
def cycleBound (n m t : Nat) : Nat :=
  if t+1 ≤ n ∧ t+3 ≤ m then
    2*t+1 + min (m-(t+3)) (2^n-2^(t+1))
  else 0

theorem cycleBound_le (n m t) : cycleBound n m t ≤ B n m := by
  unfold cycleBound
  split
  · rename_i h
    let k := min (m-(t+3)) (2^n-2^(t+1))
    have p : 2^(t+1) ≤ 2^n := Nat.pow_le_pow_right (by decide) h.1
    have a := B_extend (n := t+1) (m := t+3) (k := k) (by omega) h.1 (by unfold k; omega)
    have b := B_mono (n := n) (n' := n) (m := t+3+k) (m' := m) (by omega) (by unfold k; omega)
    have c := Cycle.budget_lower (n := t+1) (m := t+3) (t := t) (by omega) (by omega)
    change 2*t+1+k ≤ _
    omega
  · exact Nat.zero_le _

/-- Lift a concrete witness at (v,c) using any spare variables and clauses. -/
def witnessBound (v c cost n m : Nat) :=
  if v ≤ n ∧ c ≤ m then cost + min (m-c) (2^n-2^v) else 0

theorem witnessBound_le {v c cost} (a : 0 < c) (t : cost ≤ B v c) (n m) :
    witnessBound v c cost n m ≤ B n m := by
  unfold witnessBound
  split
  · rename_i h
    let k := min (m-c) (2^n-2^v)
    have p : 2^v ≤ 2^n := Nat.pow_le_pow_right (by decide) h.1
    have e := B_extend (n := v) (m := c) (k := k) a h.1 (by unfold k; omega)
    have b := B_mono (n := n) (n' := n) (m := c+k) (m' := m) (by omega) (by unfold k; omega)
    change cost+k ≤ _
    omega
  · exact Nat.zero_le _

/-- The irreducible matching on the four-dimensional cube, optionally lifted. -/
def matchingBound := witnessBound 4 8 11

theorem matchingBound_le (n m) : matchingBound n m ≤ B n m :=
  witnessBound_le (by decide) (Nat.le_trans Certificate.Eight.lower (B_le_budget 4 8)) n m

def initialBound (n m : Nat) :=
  if n = 4 ∧ m = 7 then 8
  else max (witnessBound 5 9 13 n m) (max (matchingBound n m) (min m (2^n)-1))

theorem initialBound_le (n m) : initialBound n m ≤ B n m := by
  unfold initialBound
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    exact (Nat.le_trans Certificate.Seven.lower (B_le_budget 4 7))
  · exact Nat.max_le.mpr ⟨witnessBound_le (by decide) (Nat.le_trans Certificate.Nine.lower (B_le_budget 5 9)) n m,
      Nat.max_le.mpr ⟨matchingBound_le n m,B_lower n m⟩⟩

def lower (n m : Nat) : Nat :=
  ((List.range n).map (cycleBound n m)).foldr max (initialBound n m)

theorem B_profile (n m) : B n m ≤ Small.profile n m := by
  apply (B_spec n m).2
  rintro F ⟨b,l,u⟩
  exact (Small.profile_ok n m (Small.Problem.start u b) (List.Subset.refl _)
    List.length_range l).finish

def upper (n m : Nat) :=
  if 4 ≤ m ∧ m-2 ≤ n then max (Small.profile (m-3) m) (2*m-5)
  else Small.profile n m

theorem bounds (n m) : lower n m ≤ B n m ∧ B n m ≤ upper n m := by
  constructor
  · suffices aux : ∀ L : List Nat, (L.map (cycleBound n m)).foldr max (initialBound n m) ≤ B n m
      from aux _
    intro L
    induction L with
    | nil => exact initialBound_le n m
    | cons t L ih =>
      simp only [List.map_cons,List.foldr_cons]
      exact Nat.max_le.mpr ⟨cycleBound_le n m t,ih⟩
  · unfold upper
    split
    · rename_i h
      rw [B_cut h.1 h.2]
      have := B_profile (m-3) m
      omega
    · exact B_profile n m

theorem exact_of_bounds {n m a : Nat} (h : lower n m = a ∧ upper n m = a) : B n m = a := by
  have := bounds n m
  omega

theorem B_four_plateau {m} (lo : 8 ≤ m) (hi : m ≤ 11) : B 4 m = 11 :=
  Nat.le_antisymm (Nat.le_trans (B_mono (Nat.le_refl _) hi) (bounds 4 11).2)
    (Nat.le_trans (Nat.le_trans Certificate.Eight.lower (B_le_budget 4 8)) (B_mono (Nat.le_refl _) lo))

def fourValue (m : Nat) :=
  if m ≤ 4 then m-1 else if m = 5 then 5 else if m ≤ 7 then m+1
  else if m ≤ 11 then 11 else if m ≤ 13 then m else min m 16 - 1

theorem B_four (m) : B 4 m = fourValue m := by
  by_cases sm : m < 16
  · have eq : ∀ j ∈ List.range 16, lower 4 j = fourValue j ∧ upper 4 j = fourValue j :=
      by decide +kernel
    exact exact_of_bounds (eq m (List.mem_range.mpr sm))
  · rw [B_dense (by change 16 ≤ m; omega)]
    unfold fourValue
    change 16-1 = _
    (repeat' split) <;> omega

end Beavers.Budget
