import Beavers.Restriction
import Beavers.CoverBasis
import Beavers.SingularWidth

/-! At fixed dimension, adding one clause can preserve the previous
lower bound. Saturate, then split a proper face into two. -/
namespace Beavers
open Classical Small

/-- If all clauses fix every coordinate then different vertices
cannot falsify the same clause, so there are at least 2^n clauses. -/
private theorem short_face {F n} (u : Unsat F) (size : F.length < 2^n) :
    ∃ C ∈ F, ∃ i < n, Near.Missing C i := by
  apply byContradiction
  intro no
  have pk : Packing F (Near.cube n) := by
    refine List.Pairwise.imp ?_ (Near.cube_apart n)
    rintro v w ⟨i,a,ne⟩ C c
    exact or_iff_not_imp_left.mpr fun x =>
      byContradiction fun y => no ⟨C,c,i,a,Near.missing x y ne⟩
  have := pk.size (List.Subset.refl _) u
  rw [Near.cube_length] at this
  omega

private theorem split_face {G n C i} (g : Core G empty (List.range n))
    (sat : Saturated G empty (List.range n)) (c : C ∈ G) (a : i < n)
    (miss : Near.Missing C i) :
    ∃ H, Eligible n (G.length+1) H ∧ Strengthens G H := by
  let X (b : Bool) := add (i,b) C
  let H := X false :: X true :: G.erase C
  have bound : Bounded G n := by
    rintro j ⟨D,d,t,p⟩
    exact List.mem_range.mp ((g.scope D d _ p).resolve_left id)
  have old {D} (d : D ∈ G.erase C) : D ∈ G ∧ D ≠ C :=
    ⟨List.mem_of_mem_erase d,by rintro rfl; exact g.nodup.not_mem_erase d⟩
  have fresh (b) : X b ∉ G.erase C := by
    intro m
    obtain ⟨d,ne⟩ := old m
    exact ne (g.irredundant c d (fun _ p => Or.inr (Or.inr p))).symm
  have diff : X false ≠ X true := by
    intro e
    have t : X true (i,false) := e ▸ (show X false (i,false) from Or.inl rfl)
    exact miss false (t.resolve_left (by simp))
  have inH (b) : X b ∈ H := by cases b <;> simp [H]
  have casesH {D} (d : D ∈ H) : (∃ b, D = X b) ∨ D ∈ G.erase C := by
    rcases List.mem_cons.mp d with rfl | d
    · exact Or.inl ⟨_,rfl⟩
    rcases List.mem_cons.mp d with rfl | m
    · exact Or.inl ⟨_,rfl⟩
    exact Or.inr m
  have len : H.length = G.length+1 := by
    have := List.length_pos_of_mem c
    simp only [H,List.length_cons,List.length_erase_of_mem c]; omega
  have active (j) (lt : j < n) : Uses H j := by
    obtain ⟨D,d,t,p⟩ := g.active j (List.mem_range.mpr lt)
    by_cases eq : D = C
    · subst D; exact ⟨_,inH true,t,Or.inr p⟩
    exact ⟨D,List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      ((List.mem_erase_of_ne eq).mpr d)),t,p⟩
  have unsat : Unsat H := by
    intro v model
    apply g.cover v (by simp [Sat,empty])
    intro D d
    by_cases eq : D = C
    · subst D
      obtain ⟨l,p,q⟩ := model _ (inH (!v i))
      exact ⟨_,p.resolve_left (by rintro rfl; simp at q),q⟩
    exact model D (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      ((List.mem_erase_of_ne eq).mpr d)))
  have nd : H.Nodup := by
    simp only [H,List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨diff,fresh _⟩,fresh _,g.nodup.erase _⟩
  refine ⟨H,⟨⟨?_,unsat,nd,?_⟩,active,len⟩,?_⟩
  · rintro j ⟨D,d,t,p⟩
    rcases casesH d with ⟨b,rfl⟩ | m
    · rcases p with eq | q
      · exact (Prod.mk.inj eq).1.symm ▸ a
      exact bound _ ⟨_,c,t,q⟩
    exact bound _ ⟨_,(old m).1,t,p⟩
  · intro D d
    rcases casesH d with ⟨b,rfl⟩ | m
    · obtain ⟨v,_,x,_,good⟩ := Cover.witness (l := (i,!b)) g sat (List.mem_range.mpr a) c (miss _)
      refine ⟨v,?_⟩
      intro E e ne
      rcases casesH e with ⟨r,rfl⟩ | u
      · have : r ≠ b := by rintro rfl; contradiction
        exact ⟨(i,r),Or.inl rfl,by cases b <;> cases r <;> simp_all only [Bool.not_true,
          Bool.not_false,ne_eq,not_true_eq_false]⟩
      exact good E (old u).1 (old u).2
    obtain ⟨v,_,_,good⟩ := g.private_point (old m).1
    refine ⟨v,?_⟩
    intro E e ne
    rcases casesH e with ⟨b,rfl⟩ | u
    · obtain ⟨j,p,t⟩ := good C c (Ne.symm (old m).2)
      exact ⟨j,Or.inr p,t⟩
    exact good E (old u).1 ne
  · intro D d
    rcases casesH d with ⟨b,rfl⟩ | m
    · exact ⟨C,c,fun _ p => Or.inr p⟩
    exact ⟨_,(old m).1,fun _ p => p⟩

theorem B_succ_clause {n m} (room : m < 2^n) : B n m ≤ B n (m+1) := by
  apply (B_spec n m).2
  intro F e
  obtain ⟨G,g,sat,len,w⟩ := e.core.saturate
  have u : Unsat G := fun v => g.cover v (by simp [Sat,empty])
  obtain ⟨C,c,i,a,miss⟩ := short_face u (by rw [len,e.size]; exact room)
  obtain ⟨H,h,t⟩ := split_face g sat c a miss
  rw [len,e.size] at h
  have sim : Restriction.Sim H F (fun _ => false) := by
    refine ⟨fun j p => h.active j (e.bound j p),?_⟩
    intro X x _
    obtain ⟨Y,y,s⟩ := t X x
    obtain ⟨Z,z,r⟩ := w Y y
    exact ⟨Z,z,fun j p => ⟨s _ (r _ p),rfl⟩⟩
  obtain ⟨_,_,_,_,p,l⟩ := Restriction.restrict ((B_spec n (m+1)).1 H h) sim
  exact p.mono (by omega)

/-- Monotonicity in the number of clauses through the last feasible row. -/
theorem B_mono_clauses {n j m} (le : j ≤ m) (room : m ≤ 2^n) : B n j ≤ B n m := by
  induction le with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans (ih (by omega)) (B_succ_clause room)

end Beavers
