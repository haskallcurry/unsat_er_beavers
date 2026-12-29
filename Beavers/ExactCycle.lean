import Beavers.Cycle

/-! The directed cycle uses every variable, and each edge has a private
witness. This realizes the deficiency-two upper bound at exact dimensions. -/
namespace Beavers.Cycle

private def cut (n i : Nat) : Assignment :=
  fun j => if i = n then decide (j = n) else decide (j ≤ i)

private theorem edge_sat {v : Assignment} {i j} (h : v i = false ∨ v j = true) :
    Sat v (edge i j) := by
  rcases h with p | p
  · exact ⟨(i,false),by simp [edge,clause],p⟩
  · exact ⟨(j,true),by simp [edge,clause],p⟩

private theorem edge_cut {i n j} (h : j < n) (ne : i ≠ j) : Sat (cut n i) (edge j (j+1)) := by
  apply edge_sat
  unfold cut
  split <;> simp only [decide_eq_false_iff_not,decide_eq_true_eq] <;> omega

private theorem wide_cut {n} (pos : 0 < n) {i} (m : i ≤ n) (b : Bool) :
    Sat (cut n i) (wide (n+1) b) := by
  cases b
  · by_cases eq : i = n
    · exact ⟨(0,false),⟨by change 0 < n+1; omega,rfl⟩,by simp [cut,eq,Ne.symm (Nat.ne_of_gt pos)]⟩
    exact ⟨(n,false),⟨Nat.lt_succ_self _,rfl⟩,by simp [cut,eq]; omega⟩
  · exact ⟨(i,true),⟨Nat.lt_succ_of_le m,rfl⟩,by simp [cut]⟩

theorem eligible {n} (pos : 0 < n) : Eligible (n+1) (n+3) (formula n) := by
  let L := (List.range (n+1)).map (cut n)
  let W := (fun _ => false) :: (fun _ => true) :: L
  have act (i) (a : i < n+1) : Uses (formula n) i :=
    ⟨wide (n+1) true,by simp [formula],true,a,rfl⟩
  apply Eligible.of_packing (W := W) (bounded n) act (length _) (sound (upper n)) _ (by simp [W,L])
  have other {v : Assignment} (m : v ∈ L) (b : Bool) (C : Clause) (c : C ∈ formula n) :
      Sat (fun _ => b) C ∨ Sat v C := by
    obtain ⟨i,a,rfl⟩ := List.mem_map.mp m
    have le : i ≤ n := Nat.le_of_lt_succ (List.mem_range.mp a)
    have edge (j k) : Sat (fun _ => b) (edge j k) := edge_sat (by cases b <;> simp)
    simp [formula] at c
    rcases c with rfl | rfl | rfl | ⟨j,_,rfl⟩
    · exact Or.inr (wide_cut pos le _)
    · exact Or.inr (wide_cut pos le _)
    · exact Or.inl (edge _ _)
    · exact Or.inl (edge _ _)
  apply List.pairwise_cons.mpr
  constructor
  · intro v m C c
    rcases List.mem_cons.mp m with rfl | m
    · simp [formula] at c
      rcases c with rfl | rfl | rfl | ⟨j,_,rfl⟩
      · exact Or.inr ⟨(0,true),⟨Nat.zero_lt_succ _,rfl⟩,rfl⟩
      · exact Or.inl ⟨(0,false),⟨Nat.zero_lt_succ _,rfl⟩,rfl⟩
      · exact Or.inl (edge_sat (Or.inl rfl))
      · exact Or.inl (edge_sat (Or.inl rfl))
    exact other m _ C c
  apply List.pairwise_cons.mpr
  refine ⟨fun _ m => other m _,?_⟩
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.nodup_range (n := n+1))
  intro i j a _ ne C c
  have le : i ≤ n := Nat.le_of_lt_succ (List.mem_range.mp a)
  simp [formula] at c
  rcases c with rfl | rfl | rfl | ⟨k,h,rfl⟩
  · exact Or.inl (wide_cut pos le _)
  · exact Or.inl (wide_cut pos le _)
  · by_cases e : i = n
    · subst i; exact Or.inr (edge_sat (Or.inr (by simp [cut,Ne.symm ne])))
    exact Or.inl (edge_sat (Or.inr (by simp [cut,e])))
  · by_cases e : i = k
    · subst i; exact Or.inr (edge_cut h (Ne.symm ne))
    exact Or.inl (edge_cut h e)

end Beavers.Cycle

namespace Beavers

theorem B_two {n : Nat} (h : 2 ≤ n) : B n (n+2) = 2*n-1 := by
  apply Nat.le_antisymm
  · apply (B_spec _ _).2
    intro F e
    simpa using (e.core.two (by simp [e.size])).finish
  match n with
  | 0 => omega
  | n+1 =>
    have t := (Cycle.minimum n).2 _ ((B_spec _ _).1 _ (Cycle.eligible (by omega)))
    change _ ≤ B (n+1) (n+3)
    omega

end Beavers
