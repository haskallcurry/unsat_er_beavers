import Beavers.Core

namespace Beavers

/-- A list of assignments, no two of which falsify the same input clause. -/
def Packing (F : CNF) (W : List Assignment) :=
  W.Pairwise (fun v w => ∀ C ∈ F, Sat v C ∨ Sat w C)

theorem Packing.size {F W} (h : Packing F W) {S : CNF} (sub : S ⊆ F)
    (u : Unsat S) : W.length ≤ S.length := by
  classical
  have cover : ∀ v ∈ W, ∃ C ∈ S, ¬ Sat v C := fun v _ =>
    Classical.byContradiction fun no =>
      u v (fun C c => Classical.byContradiction fun t => no ⟨C,c,t⟩)
  clear u
  induction W generalizing S with
  | nil => simp
  | cons v W ih =>
    obtain ⟨p,q⟩ := List.pairwise_cons.mp h
    obtain ⟨C,c,t⟩ := cover v (by simp)
    have le : W.length ≤ (S.erase C).length := by
      apply ih q (List.Subset.trans List.erase_subset sub)
      intro w hw
      obtain ⟨D,b,f⟩ := cover w (by simp [hw])
      have ne : D ≠ C := by
        rintro rfl
        exact f ((p w hw D (sub c)).resolve_left t)
      exact ⟨D,(List.mem_erase_of_ne ne).mpr b,f⟩
    rw [List.length_erase_of_mem c] at le
    have := List.length_pos_of_mem c
    simp only [List.length_cons]
    omega

theorem Packing.lower {F W} (h : Packing F W) {G r e}
    (d : Derive F G r e) (a : empty ∈ G) : W.length ≤ r+1 := by
  classical
  obtain ⟨S,sub,l,u⟩ := d.core a
  exact Nat.le_trans (h.size sub u) l

end Beavers
