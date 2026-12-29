import Beavers.Rename
import Beavers.Singular
import Beavers.Cycle

/-! Dominated cells for the auxiliary budget maximum. Extra clauses never help beyond
the number of assignments. For m ≥ 4, extra variables never help beyond
m-2. At that boundary the cycle already realizes the largest possible
cost of a minimal core with at most two more clauses than variables. -/
namespace Beavers
open Small

theorem Small.Core.minimum_one {F L} (s : Core F empty L) (h : F.length = L.length+1) :
    Minimum F L.length := by
  refine ⟨(s.one h).finish,?_⟩
  rintro j ⟨G,r,e,d,a,t⟩
  obtain ⟨S,sub,l,u⟩ := d.core a
  have := s.minimal _ sub (initial u)
  omega

namespace Budget

theorem B_cut {n m} (hm : 4 ≤ m) (hn : m-2 ≤ n) :
    B n m = max (B (m-3) m) (2*m-5) := by
  apply Nat.le_antisymm
  · apply (B_spec n m).2
    rintro F ⟨b,l,u⟩
    obtain ⟨G,K,g,le,_,_,s⟩ := (Problem.start u b).core
    by_cases sm : K.length ≤ m-3
    · obtain ⟨a,v⟩ := s.toProblem.renumber
      have p := (B_spec (m-3) m).1 _ ⟨fun i x => Nat.lt_of_lt_of_le (a i x) sm,
        by rw [List.length_map]; omega,v⟩
      exact (Rename.lift s g b p).mono (Nat.le_max_left ..)
    have := s.tarsi
    by_cases h : G.length = K.length+1
    · exact (in_larger (s.one h) g).finish.mono (by omega)
    exact (in_larger (s.two (by omega)) g).finish.mono (by omega)
  · apply Nat.max_le.mpr
    have := Cycle.budget_lower (n := n) (m := m) (t := m-3) (by omega) (by omega)
    exact ⟨B_mono (by omega) (Nat.le_refl _),by omega⟩

theorem B_stable {n m} (hm : 4 ≤ m) (hn : m-2 ≤ n) : B n m = B (m-2) m := by
  rw [B_cut hm hn,B_cut hm (Nat.le_refl _)]

def dominated (n m : Nat) : Bool :=
  m > 2^n || n ≥ m || (m ≥ 4 && n ≥ m-1)

/-- Every suppressed entry agrees with its immediate neighbor above or to the left. -/
theorem dominated_eq {n m} (hn : 0 < n) (hm : 2 ≤ m) (h : dominated n m) :
    B n m = B n (m-1) ∨ B n m = B (n-1) m := by
  simp [dominated] at h
  by_cases dense : 2^n < m
  · left; rw [B_dense (by omega),B_dense (by omega)]
  right
  by_cases a : 4 ≤ m
  · rw [B_stable (n := n) a (by omega),B_stable (n := n-1) a (by omega)]
  rw [B_small (by omega),B_small (by omega)]
  have l := Nat.pow_le_pow_right (by decide : 0 < 2) (show m-1 ≤ n-1 by omega)
  have r := Nat.pow_le_pow_right (by decide : 0 < 2) (show n-1 ≤ n by omega)
  have p : m ≤ 2^(m-1) := by
    match m with
    | 2 | 3 => decide
    | 0 | 1 | _+4 => omega
  omega

end Budget
end Beavers
