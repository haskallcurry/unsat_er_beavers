import Beavers.Branch
import Beavers.SixNineUpper

namespace Beavers.Small

/-- The dimensions checked by the tabulated recurrences and printed by the CLI. -/
abbrev tableVariables := 12
abbrev tableClauses := 16

def cubeCost (n m : Nat) :=
  if m+4 < 2^n then 2^n-5 else if m+3 < 2^n then 2^n-4
  else if m+1 < 2^n then 2^n-3 else if m < 2^n then 2^n-2 else 2^n-1

def basic (n m : Nat) :=
  if n = 4 ∧ m = 7 then 8 else if 5 ≤ n ∧ m = 9 then 13 else min (clauseCost m) (cubeCost n m)

theorem basic_ok (n m) : Solves n m (basic n m) := by
  intro F A L H s sub e l
  unfold basic
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    exact four_seven s sub e l
  split
  · rename_i h
    obtain ⟨_,rfl⟩ := h
    exact nine s sub l
  by_cases a : (clauseCost m) ≤ cubeCost n m
  · rw [Nat.min_eq_left a]
    exact clauseCost_ok s sub l
  rw [Nat.min_eq_right (by omega)]
  apply s.pull sub
  obtain ⟨b,u⟩ := s.renumber
  rw [e] at b
  have t : (F.map (renum L)).length ≤ m := by simpa
  unfold cubeCost
  split
  · exact Near.four_of_length b u (by omega)
  split
  · exact Near.three_of_length b u (by omega)
  split
  · exact Near.two_of_length b u (by omega)
  split
  · exact Near.one b u (by omega)
  · simpa using tree u (Frame.start b (fun _ => false))

/-- A small table of proposed upper bounds, indexed by m within each row.
Every entry is checked against the proof rules below. -/
def row : Nat → List Nat
  | 4 => [0,0,1,2,3,5,7,8,11,11,11,11,12,13,13,14,15]
  | 5 => [0,0,1,2,3,5,7,9,11,13,19,20,23,23,23,25,25]
  | 6 => [0,0,1,2,3,5,7,9,11,13,21,26,32,33,40,43,47]
  | 7 => [0,0,1,2,3,5,7,9,11,13,22,27,36,47,54,59,67]
  | 8 => [0,0,1,2,3,5,7,9,11,13,23,28,37,50,64,81,95]
  | 9 => [0,0,1,2,3,5,7,9,11,13,23,29,38,52,66,88,113]
  | 10 => [0,0,1,2,3,5,7,9,11,13,23,29,38,54,68,91,119]
  | 11 => [0,0,1,2,3,5,7,9,11,13,23,29,38,54,69,94,123]
  | 12 => [0,0,1,2,3,5,7,9,11,13,23,29,38,54,69,94,125]
  | _ => []

def profile (n m : Nat) := (row n)[m]?.getD (basic n m)

def Check (n m : Nat) : Prop :=
  basic n m ≤ profile n m ∨ Step n m (profile n m) (profile (n-1)) (profile (n-2))

instance (n m) : Decidable (Check n m) := by unfold Check; infer_instance

set_option maxHeartbeats 8000000 in
theorem checked : ∀ n ∈ List.range (tableVariables+1), ∀ m ∈ List.range (tableClauses+1), Check n m := by decide +kernel

theorem profile_ok (n m : Nat) : Solves n m (profile n m) := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    have cert : Check n m := by
      by_cases h : n < tableVariables+1 ∧ m < tableClauses+1
      · exact checked n (List.mem_range.mpr h.1) m (List.mem_range.mpr h.2)
      · left
        have nil : (row n)[m]? = none := by
          unfold tableVariables tableClauses at h
          apply List.getElem?_eq_none
          match n with
          | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => simp [row]; omega
          | 0 | 1 | 2 | 3 | _+13 => simp [row]
        simp [profile,nil]
    intro F A L H s sub e len
    rcases cert with t | step
    · exact (basic_ok n m s sub e len).mono t
    · have := step.1
      exact step.solve (ih _ (by omega)) (ih _ (by omega)) s sub e len

end Beavers.Small
