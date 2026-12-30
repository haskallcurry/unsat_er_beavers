import Beavers.ProjectionMinimal
import Beavers.LastPivot

/-! Until only one indicator of a word is left, a resolution charged
to that word cannot be charged to another. At most q words share the
same last indicator. -/
namespace Beavers.Projection
open Classical Distance

variable {k q : Nat} [NeZero q]

noncomputable def indicators (w : Word k q) := (List.finRange k).map fun i => y i w

@[simp] theorem indicators_size (w : Word k q) : (indicators w).length = k := by
  simp [indicators]

theorem common (hk : 2 ≤ k) (w : Word k q) :
    Common (formula k q) (point w) (indicators w) := by
  refine ⟨List.pairwise_map.mpr ?_,?_,?_⟩
  · exact (List.nodup_finRange _).imp (fun ne t => ne (y_eq.mp t).1)
  · intro j m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact active _ (y_lt _ _)
  intro C c no j m
  rw [point_only hk c no]
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  have t : point w (y i w) = true := by simp [point]
  rw [t]
  exact List.mem_map_of_mem (List.mem_finRange i)

private theorem separate {w u : Word k q} (ne : w ≠ u) {i j}
    (m : i ∈ indicators w) (n : i ∈ indicators u) (b : j ∈ indicators w) (diff : j ≠ i) :
    point w j ≠ point u j := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨t,_,e⟩ := List.mem_map.mp n
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp b
  obtain ⟨rfl,z⟩ := y_eq.mp e
  have d : a ≠ t := fun h => diff (by rw [h])
  have disag : u t ≠ w t := by
    intro eq
    exact ne (funext fun j => by
      by_cases h : j = t
      · rw [h,eq]
      exact (cut_iff.mp z j h).symm)
  simp [point,disagree disag d]

private theorem cap {A : List (Word k q)} (nd : A.Nodup) {i}
    (p : ∀ a ∈ A, i ∈ indicators a) : A.length ≤ q := by
  by_cases z : A.length = 0
  · omega
  obtain ⟨a,s⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero z)
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (p _ s)
  have same {b} (t : b ∈ A) : cut j b = cut j a := by
    obtain ⟨u,_,h⟩ := List.mem_map.mp (p b t)
    obtain ⟨rfl,e⟩ := y_eq.mp h
    exact e
  have inject : (A.map (fun b => b j)).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ nd
    intro b c t u ne eq
    apply ne
    funext l
    by_cases h : l = j
    · exact h.symm ▸ eq
    exact cut_iff.mp ((same t).trans (same u).symm) l h
  have b := inject.length_le_of_subset (l₂ := List.finRange q) (fun _ _ => List.mem_finRange _)
  simpa using b

theorem overlap (q : Nat) [NeZero q] (hk : 2 ≤ k) :
    Overlap (formula k q) (words k q) point indicators q :=
  ⟨Nat.pos_of_ne_zero (NeZero.ne _),words_nd _ _,fun w _ => common hk w,
    fun _ _ _ _ ne _ m n _ h d => separate ne m n h d,
    fun _ _ nd _ => cap nd⟩

/-- An integer lower bound that holds even with free introductions. -/
def lower (k q : Nat) := q^k * (k-1) + q^(k-1)

theorem resolutions (hk : 2 ≤ k) {G r e} (d : Derive (formula k q) G r e) (out : empty ∈ G) :
    lower k q ≤ r := by
  have z : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
  have t := (overlap q hk).resolutions (fun w _ => indicators_size w) d out
  rw [words_size,Overlap.due,show min 1 k = 1 by omega,Nat.mul_add,Nat.mul_one,
    ← Nat.mul_assoc] at t
  apply Nat.le_of_mul_le_mul_right _ z
  rw [lower,Nat.add_mul,← Nat.pow_succ,show (k-1).succ = k by omega]
  exact t

theorem required (hk : 2 ≤ k) {j} (p : Refutes (formula k q) j) : lower k q ≤ j := by
  obtain ⟨_,_,_,d,a,t⟩ := p
  have := resolutions hk d a; omega

theorem beaver (q : Nat) [NeZero q] (hk : 2 ≤ k) :
    lower k q ≤ B (variables k q) (count k q) :=
  required hk ((B_spec _ _).1 _ (eligible q hk))

end Beavers.Projection
