import Beavers.NineBinary

/-! A binary containing a variable with both signs occurring twice
allows a three-step elimination in a saturated nonsingular formula. -/
namespace Beavers.Small
open Classical

private theorem resolved {k C D} (p : C k) (t : Lit) :
    reduce k D C t ↔ (C t ∧ t ≠ k) ∨ (D t ∧ t ≠ flip k) := by
  obtain ⟨i,b⟩ := k
  cases b <;> simp [reduce,resolve,p,flip,or_comm]

/-- In a binary l ∨ k the other occurrence of l must contain ¬k.
Resolve this companion with the binary and replace the companion by
the result. This leaves just one occurrence of ¬k and eliminates k
with at most two further resolutions. -/
theorem Nine.Binary.eliminate {F A L C l k r} (b : Nine.Binary F A L C l k)
    (s : Core F A L) (sat : Saturated F A L) (two : 2 ≤ freq F l)
    (x : freq F k = 2) (y : freq F (flip k) = 2)
    (ih : Solves (L.length-1) (F.length-1) r) : Prove F A (r+3) := by
  obtain ⟨D,d,p,ne⟩ := s.second two C
  have q := s.companion sat b.b b.mem d ne b.q b.sub p
  let R := reduce k D C
  have sub (j) (m : R j) : A j ∨ D j := by
    rcases (resolved b.q _).mp m with ⟨t,n⟩ | ⟨t,_⟩
    · rcases (b.sub _ t).resolve_left n with rfl | z
      · exact Or.inr p
      exact Or.inl z
    exact Or.inr t
  have miss : ¬ D k := fun u => (s.live D d).opposite u q
  have pos : ¬ R k := by simp [R,resolved b.q,miss]
  have neg : ¬ R (flip k) := by simp [R,resolved b.q,(s.live C b.mem).opposite b.q]
  let G := R :: F.erase D
  have g : Problem G A L := by
    refine ⟨⟨s.valid,?_⟩,s.nd,s.free,?_⟩
    · intro v n model
      apply s.cover v n
      intro E e
      by_cases eq : E = D
      · subst E
        obtain ⟨j,t,u⟩ := model _ List.mem_cons_self
        exact ⟨j,(sub _ t).resolve_left (fun w => n ⟨_,w,u⟩),u⟩
      exact model _ (List.mem_cons_of_mem _ ((List.mem_erase_of_ne eq).mpr e))
    intro E e j u
    rcases List.mem_cons.mp e with rfl | z
    · exact (sub _ u).elim Or.inl (s.scope D d _)
    exact s.scope _ (List.mem_of_mem_erase z) _ u
  have cnt (j : Lit) : freq F j = freq (D :: F.erase D) j :=
    ((List.perm_cons_erase d).filter (fun E : Clause => decide (E j))).length_eq
  have high : freq G k = 2 := by rw [← x,cnt]; simp [G,freq,pos,miss]
  have low : freq G (flip k) = 1 := by
    rw [cnt] at y
    simp [G,freq,neg,q] at y ⊢
    omega
  have thin : ¬ Repeated G (flip k) := fun h => by have := h.two; omega
  obtain ⟨E,e,u⟩ := occurs_iff.mpr (show 0 < freq G (flip k) by omega)
  have no : ¬ E k := by
    rcases List.mem_cons.mp e with rfl | m
    · exact pos
    exact fun z => (s.live _ (List.mem_of_mem_erase m)).opposite z u
  have incl : G ⊆ R :: F := List.cons_subset_cons _ List.erase_subset
  have w := bounded_elim g incl b.b e u no thin (by
    simp only [G,List.length_cons,List.length_erase_of_mem d]; omega) ih
  obtain ⟨J,t,X,h,a,v,le⟩ := w
  exact ⟨J,1+t,X,(reduce_line Derive.start b.mem d b.q q).trans h,a,v,by omega⟩

end Beavers.Small
