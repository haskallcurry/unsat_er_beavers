import Beavers.NineBinary

/-! Elimination at a binary with a literal whose opposite occurs twice.
We retain all other variables, so exact-size bounds still apply. -/
namespace Beavers.Small
open Classical

theorem reduce_of_mem {k C D} (p : C k) (t : Lit) :
    reduce k D C t ↔ (C t ∧ t ≠ k) ∨ (D t ∧ t ≠ flip k) := by
  obtain ⟨i,b⟩ := k
  cases b <;> simp [reduce,resolve,p,flip,or_comm]

/-- A minimal core after replacing D by its resolvent with C can lose
at most one clause. A missing variable would have lost all its original
occurrences, so under the full-degree hypothesis every variable survives. -/
private theorem replace_core {F A L C D k} (s : Core F A L) (full : Full F L)
    (c : C ∈ F) (d : D ∈ F) (g : Problem (reduce k D C :: F.erase D) A L) :
    ∃ H, H ⊆ reduce k D C :: F.erase D ∧ Core H A L ∧ H.length ≤ F.length ∧
      F.length ≤ H.length+1 := by
  let R := reduce k D C
  let G := R :: F.erase D
  obtain ⟨H,K,sub,le,_,_,h⟩ := g.core
  have pos := List.length_pos_of_mem d
  have len : G.length = F.length := by
    simp only [G,List.length_cons,List.length_erase_of_mem d]; omega
  change H.length ≤ G.length at le
  have u : R ∈ H := by
    apply byContradiction
    intro no
    have e : H ⊆ F.erase D := by
      intro E t
      exact (List.mem_cons.mp (sub t)).resolve_left (by rintro rfl; contradiction)
    have := h.nodup.length_le_of_subset e
    have := s.minimal _ (List.Subset.trans e List.erase_subset) h.toState
    have := List.length_erase_of_mem d
    omega
  have after : H.erase R ⊆ F := by
    intro E t
    have m := sub (List.mem_of_mem_erase t)
    exact List.mem_of_mem_erase ((List.mem_cons.mp m).resolve_left
      (by rintro rfl; exact h.nodup.not_mem_erase t))
  have small : F.length ≤ H.length+1 := by
    have alt : State (C :: D :: H.erase R) A := by
      refine ⟨s.valid,fun v a model => h.cover v a ?_⟩
      intro E t
      by_cases eq : E = R
      · subst E
        have b := model C List.mem_cons_self
        have f := model D (List.mem_cons_of_mem _ List.mem_cons_self)
        unfold R reduce
        split
        · split
          · exact sat_resolve _ b f
          exact sat_resolve _ f b
        exact b
      exact model _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        ((List.mem_erase_of_ne eq).mpr t)))
    have := s.minimal _ (List.cons_subset.mpr ⟨c,List.cons_subset.mpr ⟨d,after⟩⟩) alt
    have := List.length_pos_of_mem u
    simp only [List.length_cons,List.length_erase_of_mem u] at *
    omega
  refine ⟨H,sub,⟨⟨h.toState,s.nd,s.free,fun E e => g.scope E (sub e)⟩,h.minimal,?_⟩,
    Nat.le_trans le (Nat.le_of_eq len),small⟩
  intro i a
  obtain ⟨v,n⟩ : ∃ v, ¬ D (i,v) := by
    by_cases b : D (i,true)
    · exact ⟨false,(s.live D d).opposite b⟩
    exact ⟨true,b⟩
  let j := (i,v)
  have f : 2 ≤ freq G j := by
    have e : freq F j = freq (D :: F.erase D) j :=
      ((List.perm_cons_erase d).filter (fun E : Clause => decide (E j))).length_eq
    have t := full j a
    rw [e] at t
    by_cases b : R j <;> simp [G,freq,b,show ¬ D j from n] at t ⊢ <;> omega
  have w : dropLit H j ⊆ dropLit G j := by
    intro E m
    obtain ⟨b,t⟩ := in_drop.mp m
    exact in_drop.mpr ⟨sub b,t⟩
  have q : (dropLit H j).length ≤ (dropLit G j).length :=
    (h.nodup.sublist List.filter_sublist).length_le_of_subset w
  have := freq_add G j
  have := freq_add H j
  obtain ⟨E,e,t⟩ := occurs_iff.mpr (show 0 < freq H j by omega)
  exact ⟨E,e,v,t⟩

private theorem freq_sub {H G : CNF} (nd : H.Nodup) (sub : H ⊆ G) (l) :
    freq H l ≤ freq G l := by
  unfold freq
  apply (nd.sublist List.filter_sublist).length_le_of_subset
  intro C c
  obtain ⟨d,t⟩ := List.mem_filter.mp c
  exact List.mem_filter.mpr ⟨sub d,t⟩

/-- Resolve a companion of l ∨ k with that binary to remove ¬k
from the companion. Just one occurrence of ¬k remains. Eliminating
the variable now costs at most the original frequency of k. -/
theorem Nine.Binary.eliminate {F A L C l k r} (b : Nine.Binary F A L C l k)
    (s : Core F A L) (sat : Saturated F A L) (full : Full F L)
    (y : freq F (flip k) = 2)
    (ih : ∀ G, Core G A (L.erase k.1) →
      G.length+1 ≤ F.length → F.length ≤ G.length+2 → Prove G A r) :
    Prove F A (r+freq F k+1) := by
  have two := full l b.a
  obtain ⟨D,d,p,ne⟩ := s.second two C
  have q := s.companion sat b.b b.mem d ne b.q b.sub p
  let R := reduce k D C
  have sub (j) (m : R j) : A j ∨ D j := by
    rcases (reduce_of_mem b.q _).mp m with ⟨t,n⟩ | ⟨t,_⟩
    · rcases (b.sub _ t).resolve_left n with rfl | z
      · exact Or.inr p
      exact Or.inl z
    exact Or.inr t
  have miss : ¬ D k := fun u => (s.live D d).opposite u q
  have pos : ¬ R k := by simp [R,reduce_of_mem b.q,miss]
  have neg : ¬ R (flip k) := by simp [R,reduce_of_mem b.q,(s.live C b.mem).opposite b.q]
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
  have high : freq G k = freq F k := by rw [cnt]; simp [G,freq,pos,miss]
  have low : freq G (flip k) = 1 := by
    rw [cnt] at y
    simp [G,freq,neg,q] at y ⊢
    omega
  obtain ⟨H,subH,h,le,ge⟩ := replace_core s full b.mem d g
  change H ⊆ G at subH
  have few : freq H (flip k) = 1 := by
    have := freq_sub h.nodup subH (flip k)
    have := occurs_iff.mp (h.occurs (l := flip k) b.b)
    omega
  have t := h.elim_cost b.b few (k := r) (by
    intro T z e
    exact ih T z (by omega) (by omega))
  have u := freq_sub h.nodup subH k
  have incl : G ⊆ R :: F := List.cons_subset_cons _ List.erase_subset
  obtain ⟨J,t,X,h,a,v,le⟩ := in_larger t (List.Subset.trans subH incl)
  exact ⟨J,1+t,X,(reduce_line Derive.start b.mem d b.q q).trans h,a,v,by omega⟩

end Beavers.Small
