import Beavers.Number
import Beavers.CoreStep
import Beavers.Three
import Beavers.FiveTenUpper
import Beavers.SixTenExact
import Beavers.SevenTenExact

/-! Proposed costs for exact minimal problems and for their subproblems.
The rows are checked in increasing order of dimension. -/
namespace Beavers.Small.CoreStep

private def pair (r p : List Nat) : Row :=
  ⟨fun i => r[i]?.getD 0,fun i => p[i]?.getD 0⟩

def row : Nat → Row
  | 5 => pair [0,0,0,0,0,0,5,9,10,13,15,20,23,23,23,25,25]
              [0,0,1,2,3,5,7,9,11,13,15,20,23,23,23,25,25]
  | 6 => pair [0,0,0,0,0,0,0,6,11,13,16,23,27,32,37,41,47]
              [0,0,1,2,3,5,7,9,11,13,16,23,27,32,37,41,47]
  | 7 => pair [0,0,0,0,0,0,0,0,7,13,15,25,28,37,47,51,61]
              [0,0,1,2,3,5,7,9,11,13,16,25,28,37,47,51,61]
  | 8 => pair [0,0,0,0,0,0,0,0,0,8,15,20,29,41,51,63,76]
              [0,0,1,2,3,5,7,9,11,13,16,25,29,41,51,63,76]
  | 9 => pair [0,0,0,0,0,0,0,0,0,0,9,17,29,36,50,71,83]
              [0,0,1,2,3,5,7,9,11,13,16,25,29,41,51,71,83]
  | 10 => pair [0,0,0,0,0,0,0,0,0,0,0,10,19,33,47,66,87]
              [0,0,1,2,3,5,7,9,11,13,16,25,29,41,51,71,87]
  | 11 => pair [0,0,0,0,0,0,0,0,0,0,0,0,11,21,37,53,81]
              [0,0,1,2,3,5,7,9,11,13,16,25,29,41,51,71,87]
  | 12 => pair [0,0,0,0,0,0,0,0,0,0,0,0,0,12,23,41,67]
              [0,0,1,2,3,5,7,9,11,13,16,25,29,41,51,71,87]
  | n => ⟨profile n,profile n⟩

def Claim (n m k : Nat) :=
  m ≤ n ∨ (m = n+1 ∧ n ≤ k) ∨ (m = n+2 ∧ 2*n-1 ≤ k) ∨
  (4 ≤ n ∧ m = n+3 ∧ 4*n-7 ≤ k) ∨
  (n = 5 ∧ m = 8 ∧ 10 ≤ k) ∨ (n = 5 ∧ m = 10 ∧ 15 ≤ k) ∨
  (n = 6 ∧ m = 10 ∧ 16 ≤ k) ∨ (n = 7 ∧ m = 10 ∧ 15 ≤ k) ∨
  (n = 8 ∧ m = 11 ∧ 20 ≤ k) ∨
  profile n m ≤ k ∨
  (m ≤ n+n+1 ∧ deficiencyCost n m ≤ k) ∨
  Check n m k (row (n-1)) (row (n-2)) (row (n-3))

def Valid (n m : Nat) :=
  Claim n m ((row n).exactSize m) ∧
  (∀ i ∈ List.range (m+1), (row n).exactSize i ≤ (row n).budget m) ∧
  (0 < n → (row (n-1)).budget m ≤ (row n).budget m)

instance (n m k) : Decidable (Claim n m k) := by unfold Claim; infer_instance
instance (n m) : Decidable (Valid n m) := by unfold Valid; infer_instance

set_option maxHeartbeats 12000000 in
private theorem checked : ∀ n ∈ List.range (tableVariables+1), ∀ m ∈ List.range (tableClauses+1), Valid n m := by decide +kernel

theorem valid {n m} (hn : n ≤ tableVariables) (hm : m ≤ tableClauses) : Valid n m :=
  checked n (List.mem_range.mpr (by omega)) m (List.mem_range.mpr (by omega))

theorem monotone {n j m} (hn : n ≤ tableVariables) (hm : m ≤ tableClauses) (hj : j ≤ n) :
    (row j).budget m ≤ (row n).budget m := by
  induction hj with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans (ih (by omega)) ((valid hn hm).2.2 (by omega))

theorem sound {n m} (hn : n ≤ tableVariables) (hm : m ≤ tableClauses) : Sound (row n) n m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have tight (i) (hi : i ≤ m) : CoreCost n i ((row n).exactSize i) := by
      intro F A L s dim len
      rcases (valid hn (Nat.le_trans hi hm)).1 with t | ⟨a,t⟩ | ⟨a,t⟩ |
          ⟨dim3,len3,t⟩ | ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩ |
          ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩ | ⟨rfl,rfl,t⟩ | t | ⟨limit,t⟩ | step
      · have := s.tarsi; omega
      · exact (s.one (by omega)).mono (by omega)
      · exact (s.two (by omega)).mono (by omega)
      · exact (s.three (by omega) (by omega)).mono (by omega)
      · exact (five_eight_ten s dim len).mono t
      · exact (five_ten_fifteen s dim len).mono t
      · exact (six_ten_sixteen s dim len).mono t
      · exact (seven_ten_fifteen s dim len).mono t
      · exact (eight_eleven_twenty s dim len).mono t
      · exact (profile_ok n i s.toProblem (List.Subset.refl _) dim (by omega)).mono t
      · apply Prove.mono _ t
        unfold deficiencyCost
        rw [← dim]
        exact s.linear (Nat.min_le_right ..) (by omega)
      · have := step.1
        have prev (j) (a : j < n) : Sound (row j) j i := by
          have z := ih j a (by omega)
          exact ⟨fun _ u => z.exactSize _ (by omega),fun _ u => z.budget _ (by omega)⟩
        exact solve (prev _ (by omega)) (prev _ (by omega)) (prev _ (by omega)) step s dim len
    refine ⟨tight,?_⟩
    intro i hi F A L H state sub dim len
    obtain ⟨G,K,w,c,_,d,s⟩ := state.core
    have gh := List.Subset.trans w sub
    by_cases e : K.length = n
    · exact in_larger ((tight G.length (by omega) s e rfl).mono
        ((valid hn (by omega : i ≤ tableClauses)).2.1 _ (List.mem_range.mpr (by omega)))) gh
    have z := ih K.length (by omega) (by omega)
    exact (z.budget i hi s.toProblem gh rfl (by omega)).mono
      (monotone hn (by omega) (by omega))

theorem upper {n m} (hn : n ≤ tableVariables) (hm : m ≤ tableClauses) : CoreCost n m ((row n).exactSize m) :=
  (sound hn hm).exactSize m (Nat.le_refl _)

end Beavers.Small.CoreStep
