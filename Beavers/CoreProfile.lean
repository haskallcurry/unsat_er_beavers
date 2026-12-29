import Beavers.CoreStep
import Beavers.Profile
import Beavers.FiveEightUpper

/-! Proposed costs for exact minimal problems and for their subproblems.
The rows are checked in increasing order of dimension. -/
namespace Beavers.Small.CoreStep

private def pair (r p : List Nat) : Row :=
  ⟨fun i => r[i]?.getD 0,fun i => p[i]?.getD 0⟩

def row : Nat → Row
  | 5 => pair [0,0,0,0,0,0,5,9,10,13,19,20,23,23,23,25,25]
              [0,0,1,2,3,5,7,9,11,13,19,20,23,23,23,25,25]
  | 6 => pair [0,0,0,0,0,0,0,6,11,17,20,25,32,33,40,43,47]
              [0,0,1,2,3,5,7,9,11,17,20,25,32,33,40,43,47]
  | 7 => pair [0,0,0,0,0,0,0,0,7,13,21,29,35,43,53,58,66]
              [0,0,1,2,3,5,7,9,11,17,21,29,35,43,53,58,66]
  | 8 => pair [0,0,0,0,0,0,0,0,0,8,15,25,37,51,59,73,89]
              [0,0,1,2,3,5,7,9,11,17,21,29,37,51,59,73,89]
  | 9 => pair [0,0,0,0,0,0,0,0,0,0,9,17,31,45,63,89,103]
              [0,0,1,2,3,5,7,9,11,17,21,29,37,51,63,89,103]
  | 10 => pair [0,0,0,0,0,0,0,0,0,0,0,10,19,37,53,77,109]
              [0,0,1,2,3,5,7,9,11,17,21,29,37,51,63,89,109]
  | n => ⟨profile n,profile n⟩

def Claim (n m k : Nat) :=
  m ≤ n ∨ (m = n+1 ∧ n ≤ k) ∨ (m = n+2 ∧ 2*n-1 ≤ k) ∨
  (n = 5 ∧ m = 8 ∧ 10 ≤ k) ∨ profile n m ≤ k ∨
  Check n m k (row (n-1)) (row (n-2))

def Valid (n m : Nat) :=
  Claim n m ((row n).exactSize m) ∧
  (∀ i ∈ List.range (m+1), (row n).exactSize i ≤ (row n).budget m) ∧
  (0 < n → (row (n-1)).budget m ≤ (row n).budget m)

instance (n m k) : Decidable (Claim n m k) := by unfold Claim; infer_instance
instance (n m) : Decidable (Valid n m) := by unfold Valid; infer_instance

set_option maxHeartbeats 12000000 in
private theorem checked : ∀ n ∈ List.range 11, ∀ m ∈ List.range 17, Valid n m := by decide +kernel

theorem valid {n m} (hn : n ≤ 10) (hm : m ≤ 16) : Valid n m :=
  checked n (List.mem_range.mpr (by omega)) m (List.mem_range.mpr (by omega))

theorem monotone {n j m} (hn : n ≤ 10) (hm : m ≤ 16) (hj : j ≤ n) :
    (row j).budget m ≤ (row n).budget m := by
  induction hj with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans (ih (by omega)) ((valid hn hm).2.2 (by omega))

theorem sound {n m} (hn : n ≤ 10) (hm : m ≤ 16) : Sound (row n) n m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have tight (i) (hi : i ≤ m) : CoreCost n i ((row n).exactSize i) := by
      intro F A L s dim len
      rcases (valid hn (Nat.le_trans hi hm)).1 with t | ⟨a,t⟩ | ⟨a,t⟩ | ⟨rfl,rfl,t⟩ | t | step
      · have := s.tarsi; omega
      · exact (s.one (by omega)).mono (by omega)
      · exact (s.two (by omega)).mono (by omega)
      · exact (five_eight_ten s dim len).mono t
      · exact (profile_ok n i s.toProblem (List.Subset.refl _) dim (by omega)).mono t
      · have := step.1
        have prev (j) (a : j < n) : Sound (row j) j i := by
          have z := ih j a (by omega)
          exact ⟨fun _ u => z.exactSize _ (by omega),fun _ u => z.budget _ (by omega)⟩
        exact solve (prev _ (by omega)) (prev _ (by omega)) step s dim len
    refine ⟨tight,?_⟩
    intro i hi F A L H state sub dim len
    obtain ⟨G,K,w,c,_,d,s⟩ := state.core
    have gh := List.Subset.trans w sub
    by_cases e : K.length = n
    · exact in_larger ((tight G.length (by omega) s e rfl).mono
        ((valid hn (by omega : i ≤ 16)).2.1 _ (List.mem_range.mpr (by omega)))) gh
    have z := ih K.length (by omega) (by omega)
    exact (z.budget i hi s.toProblem gh rfl (by omega)).mono
      (monotone hn (by omega) (by omega))

theorem upper {n m} (hn : n ≤ 10) (hm : m ≤ 16) : CoreCost n m ((row n).exactSize m) :=
  (sound hn hm).exactSize m (Nat.le_refl _)

end Beavers.Small.CoreStep
