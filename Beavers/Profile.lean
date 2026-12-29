import Beavers.FourSeven
import Beavers.SevenUpper

namespace Beavers.Small

def cubeCost (n m : Nat) :=
  if m+4 < 2^n then 2^n-5 else if m+3 < 2^n then 2^n-4
  else if m+1 < 2^n then 2^n-3 else if m < 2^n then 2^n-2 else 2^n-1

def basic (n m : Nat) :=
  if n = 4 ∧ m = 7 then 8 else min (if m = 7 then 9 else cap m) (cubeCost n m)

theorem basic_ok (n m) : Solves n m (basic n m) := by
  intro F A L H s sub e l
  unfold basic
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    exact four_seven s sub e l
  by_cases a : (if m = 7 then 9 else cap m) ≤ cubeCost n m
  · rw [Nat.min_eq_left a]
    split
    · subst m; exact seven s.toState sub l
    · exact by_clauses m s.toState sub l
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
  | 5 => [0,0,1,2,3,5,7,9,15,19,20,20,23,23,23,25,25]
  | 6 => [0,0,1,2,3,5,7,9,15,23,31,33,39,40,43,44,47]
  | 7 => [0,0,1,2,3,5,7,9,15,23,31,47,55,63,71,73,80]
  | 8 => [0,0,1,2,3,5,7,9,15,23,31,47,63,90,104,113,127]
  | 9 => [0,0,1,2,3,5,7,9,15,23,31,47,63,95,127,169,186]
  | _ => []

def profile (n m : Nat) := (row n)[m]?.getD (basic n m)

/-- If no binary or shorter clause exists, the selected two subproblems
have total size at most (2-3/n)m. -/
def Check (n m : Nat) : Prop :=
  basic n m ≤ profile n m ∨
    (3 ≤ n ∧ profile (n-1) (m-1) + profile (n-2) (m-2) + 2 ≤ profile n m ∧
     ∀ i ∈ List.range (m+1), ∀ j ∈ List.range (m+1),
       (i+j)*n + 3*m ≤ 2*n*m → profile (n-1) i + profile (n-1) j + 1 ≤ profile n m)

instance (n m) : Decidable (Check n m) := by unfold Check; infer_instance

set_option maxHeartbeats 4000000 in
theorem checked : ∀ n ∈ List.range 10, ∀ m ∈ List.range 17, Check n m := by decide +kernel

theorem profile_ok (n m : Nat) : Solves n m (profile n m) := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    have cert : Check n m := by
      by_cases h : n < 10 ∧ m < 17
      · exact checked n (List.mem_range.mpr h.1) m (List.mem_range.mpr h.2)
      · left
        have nil : (row n)[m]? = none := by
          apply List.getElem?_eq_none
          match n with
          | 4 | 5 | 6 | 7 | 8 | 9 => simp [row]; omega
          | 0 | 1 | 2 | 3 | _+10 => simp [row]
        simp [profile,nil]
    intro F A L H s sub e len
    rcases cert with t | ⟨hn,x,y⟩
    · exact (basic_ok n m s sub e len).mono t
    obtain ⟨G,g,le,z,live⟩ := s.clean
    have gh := List.Subset.trans g sub
    by_cases small : ∃ C ∈ G, (vars C L).length ≤ 2
    · obtain ⟨C,c,w⟩ := small
      obtain ⟨v,p⟩ := live C c
      exact (binary_bound z gh c v p w (Nat.le_trans le len)
        (k := profile (n-1) (m-1)) (j := profile (n-2) (m-2))
        (by rw [e]; exact ih (n-1) (by omega) (m-1)) (by rw [e]; exact ih (n-2) (by omega) (m-2))).mono x
    obtain ⟨i,a,h⟩ := pivot (L := L) (F := G) (by omega) (fun C c =>
      Nat.lt_of_not_ge (fun w => small ⟨C,c,w⟩))
    let l := (dropLit G (i,false)).length
    let r := (dropLit G (i,true)).length
    have lim (b) : (dropLit G (i,b)).length ≤ m :=
      Nat.le_trans (List.length_filter_le ..) (Nat.le_trans le len)
    have bound : (l+r)*n + 3*m ≤ 2*n*m := by
      unfold branches at h
      rw [e,Nat.add_comm, Nat.add_comm (dropLit G (i,true)).length] at h
      have t := Nat.mul_le_mul_right (m-G.length) (show 3 ≤ 2*n by omega)
      rw [Nat.mul_sub,Nat.mul_sub] at t
      have := Nat.mul_le_mul_left (2*n) (show G.length ≤ m by omega)
      unfold l r
      omega
    have p (b) := ih (n-1) (by omega) _ (z.step a b) (List.Subset.trans drop_sub gh)
      (by rw [List.length_erase_of_mem a,e]) (Nat.le_refl _)
    exact ((p false).split (p true)).mono (y l (List.mem_range.mpr (Nat.lt_succ_of_le (lim false)))
      r (List.mem_range.mpr (Nat.lt_succ_of_le (lim true))) bound)

end Beavers.Small
