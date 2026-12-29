import Beavers.BinaryElim

/-! A wide clause in which two literals occur twice yields two
singular variables when the clause is removed. Their remaining
occurrences are in distinct clauses. The order of elimination can
be chosen so that the second elimination does not become costlier. -/
namespace Beavers.Small
open Classical

variable {F A L C D E j t}

/-- Two different variables whose signs occur twice cannot have
both of those clauses in common in a saturated formula. -/
theorem Core.separate (s : Core F A L) (sat : Saturated F A L)
    (a : j.1 ∈ L) (b : t.1 ∈ L) (ne : j.1 ≠ t.1)
    (c : C ∈ F) (p : C j) (q : C t) (u : freq F j = 2) (w : freq F t = 2)
    (d : D ∈ F) (other : C ≠ D) (v : D j) : ¬ D t := by
  intro z
  have cover {l} (f : C l) (g : D l) (e : freq F l = 2) (T) (m : T ∈ F) (r : T l) :
      T = C ∨ T = D := by
    apply byContradiction
    intro no
    have nd : [T,C,D].Nodup := by simp [other,no]
    have sub : [T,C,D] ⊆ F.filter fun X => decide (X l) := by
      simp [List.cons_subset,m,c,d,r,f,g]
    have three : 3 ≤ freq F l := nd.length_le_of_subset sub
    omega
  apply ne
  apply congrArg Prod.fst
  apply s.distinct sat a b
  · intro T m r
    rcases cover p v u T m r with rfl | rfl <;> assumption
  · intro T m r
    rcases cover q z w T m r with rfl | rfl <;> assumption

/-- Resolving the two main clauses must not give a tautology. -/
private theorem order (s : Core F A L) (a : j.1 ∈ L) (ne : t.1 ≠ j.1)
    (d : D ∈ F) (e : E ∈ F) (p : D j) (q : E t) (one : freq F j = 1) :
    ¬ D (flip t) ∨ ¬ E (flip j) := by
  apply or_iff_not_imp_right.mpr
  intro no
  have r := Classical.not_not.mp no
  intro z
  have h := s.elim (l := flip j) a d (by rwa [flip_flip]) (by rwa [flip_flip])
  have m : reduce (flip j) D E ∈ eliminate (flip j) D F := by
    apply List.mem_map_of_mem
    exact in_drop.mpr ⟨e,(s.live E e).opposite r⟩
  have v := h.live _ m
  have u : reduce (flip j) D E t := (reduce_of_mem r _).mpr
    (Or.inl ⟨q,fun eq => by have e := congrArg Prod.fst eq; exact ne e⟩)
  exact v.opposite u ((reduce_of_mem r _).mpr (Or.inr ⟨z,fun eq => by have e := congrArg Prod.fst eq; exact ne e⟩))

private theorem first (s : Core F A L) (a : j.1 ∈ L) (b : t.1 ∈ L) (ne : t.1 ≠ j.1)
    (d : D ∈ F) (p : D j) (one : freq F j = 1) (two : freq F t = 1)
    (x : freq F (flip j) ≤ 2) (y : freq F (flip t) ≤ 2)
    (u : ¬ D t) (v : ¬ D (flip t)) {r : Nat}
    (ih : ∀ {G K}, Core G A K → K.length = L.length-2 → G.length = F.length-2 → Prove G A r) :
    Prove F A (r+4) := by
  have h := s.elim (l := flip j) a d (by rwa [flip_flip]) (by rwa [flip_flip])
  let G := eliminate (flip j) D F
  have m : t.1 ∈ L.erase (flip j).1 := (List.mem_erase_of_ne ne).mpr b
  have w : freq G t = 1 := by
    have le : freq G t ≤ freq F t := elim_not_more u
    have pos : 0 < freq G t := occurs_iff.mp (h.occurs m)
    omega
  have len : G.length + 1 = F.length := by
    have := freq_add F j
    simp only [G,eliminate,List.length_map,flip_flip]; omega
  have q := h.elim_cost (l := flip t) (k := r) m (by rw [flip_flip]; exact w) (by
    intro T g l
    apply ih g
    · change ((L.erase j.1).erase t.1).length = L.length-2
      change t.1 ∈ L.erase j.1 at m
      rw [List.length_erase_of_mem m,List.length_erase_of_mem a]; omega
    · change T.length+1 = G.length at l
      omega)
  have f : freq G (flip t) ≤ freq F (flip t) := elim_not_more v
  have o := by_elim (l := flip j) d (by rwa [flip_flip]) q
  change Prove F A (r+freq G (flip t)+freq F (flip j)) at o
  exact o.mono (by omega)

theorem Core.two_singles (s : Core F A L) (a : j.1 ∈ L) (b : t.1 ∈ L) (ne : t.1 ≠ j.1)
    (d : D ∈ F) (e : E ∈ F) (p : D j) (q : E t) (miss : ¬ D t)
    (one : freq F j = 1) (two : freq F t = 1)
    (x : freq F (flip j) ≤ 2) (y : freq F (flip t) ≤ 2) {r : Nat}
    (ih : ∀ {G K}, Core G A K → K.length = L.length-2 → G.length = F.length-2 → Prove G A r) :
    Prove F A (r+4) := by
  rcases order s a ne d e p q one with u | v
  · exact first s a b ne d p one two x y miss u ih
  have n : ¬ E j := fun z => miss ((eq_of_once (Nat.le_of_eq one) d e p z).symm ▸ q)
  exact first s b a (Ne.symm ne) e q two one y x n v ih

/-- Two variables in a wide clause apart from the pivot. -/
theorem Core.companions {l} (s : Core F A L) (wide : 3 ≤ (vars C L).length)
    (a : l.1 ∈ L) (p : C l) :
    ∃ j t : Lit, j.1 ∈ L.erase l.1 ∧ t.1 ∈ L.erase l.1 ∧ t.1 ≠ j.1 ∧ C j ∧ C t := by
  let V := (vars C L).erase l.1
  have nd : (vars C L).Nodup := s.nd.sublist List.filter_sublist
  have vl : 2 ≤ V.length := by unfold V; rw [List.length_erase_of_mem (lit_mem a p)]; omega
  obtain ⟨i,u⟩ := List.exists_mem_of_length_pos (show 0 < V.length by omega)
  obtain ⟨j,r⟩ := List.exists_mem_of_length_pos
    (show 0 < (V.erase i).length by rw [List.length_erase_of_mem u]; omega)
  have ne : j ≠ i := by rintro rfl; exact (nd.erase _).not_mem_erase r
  have get {i} (m : i ∈ V) : i ∈ L.erase l.1 ∧ ∃ b, C (i,b) := by
    have n : i ≠ l.1 := by rintro rfl; exact nd.not_mem_erase m
    obtain ⟨z,h⟩ := mem_vars.mp (List.mem_of_mem_erase m)
    exact ⟨(List.mem_erase_of_ne n).mpr z,h.elim (fun t => ⟨true,t⟩) (fun t => ⟨false,t⟩)⟩
  obtain ⟨m,v,x⟩ := get u
  obtain ⟨z,w,y⟩ := get (List.mem_of_mem_erase r)
  exact ⟨(i,v),(j,w),m,z,ne,x,y⟩

end Beavers.Small
