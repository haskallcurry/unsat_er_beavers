import Beavers.Literals
import Beavers.Number

/-! Comparing input length with the number of clauses and variables. -/
namespace Beavers
open Classical Small

variable {F : CNF} {n m : Nat} {C : Clause}

theorem literalCount_cons (n C F) :
    literalCount n (C :: F) = literalWidth n C + literalCount n F := rfl

theorem literalCount_zero (F) : literalCount 0 F = 0 := by
  induction F with
  | nil => rfl
  | cons C F ih => simp [literalCount_cons,literalWidth_zero,ih]

theorem literalCount_succ (n F) : literalCount (n+1) F = literalCount n F + degree F n := by
  induction F with
  | nil => simp [literalCount,degree,freq]
  | cons C F ih =>
    rw [literalCount_cons,literalCount_cons,ih,literalWidth_succ]
    by_cases a : C (n,true) <;> by_cases b : C (n,false) <;>
      simp [degree,freq,a,b] <;> omega

theorem literalCount_degrees (n F) :
    literalCount n F = ((List.range n).map (degree F)).sum := by
  induction n with
  | zero => simp [literalCount_zero]
  | succ n ih => simp [literalCount_succ,List.range_succ,ih]

theorem Eligible.width_pos (e : Eligible n m F) (p : 0 < n) (c : C ∈ F) :
    0 < literalWidth n C := by
  obtain ⟨D,d,b,h⟩ := e.active 0 p
  have someLit : ∃ l, C l := by
    by_cases same : C = D
    · exact ⟨(0,b),same.symm ▸ h⟩
    obtain ⟨v,a⟩ := e.essential _ d
    obtain ⟨l,u,_⟩ := a _ c same
    exact ⟨l,u⟩
  obtain ⟨⟨i,s⟩,l⟩ := someLit
  have t := e.bound i ⟨C,c,s,l⟩
  exact literalWidth_ge (L := [(i,s)]) (by simp) (by simpa) (by simpa)

theorem Eligible.clauses_le_literals (e : Eligible n m F) (p : 0 < n) :
    m ≤ literalCount n F := by
  have aux (G : CNF) (u : G ⊆ F) : G.length ≤ literalCount n G := by
    induction G with
    | nil => exact Nat.zero_le _
    | cons D G ih =>
      obtain ⟨d,r⟩ := List.cons_subset.mp u
      have := e.width_pos p d
      have := ih r
      change G.length+1 ≤ literalWidth n D + literalCount n G
      omega
  rw [← e.size]
  exact aux F (List.Subset.refl _)

theorem Eligible.twice_variables (e : Eligible n m F) :
    2*n ≤ literalCount n F := by
  have d (i) (lt : i < n) : 2 ≤ degree F i := by
    have := occurs_iff.mp (e.core.occurs (l := (i,true)) (List.mem_range.mpr lt))
    have := occurs_iff.mp (e.core.occurs (l := (i,false)) (List.mem_range.mpr lt))
    unfold degree; omega
  rw [literalCount_degrees]
  have aux (L : List Nat) (u : ∀ i ∈ L, i < n) : 2 * L.length ≤ (L.map (degree F)).sum := by
    induction L with
    | nil => simp
    | cons i L ih =>
      have := ih (fun j h => u _ (List.mem_cons_of_mem _ h))
      have := d _ (u _ List.mem_cons_self)
      rw [List.length_cons,List.map_cons,List.sum_cons]
      omega
  simpa only [List.length_range] using aux (List.range n) (fun _ m => List.mem_range.mp m)

end Beavers
