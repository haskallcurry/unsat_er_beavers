import Beavers.Degree

/-! Singular elimination reduces both the number of variables and the
clause budget. The cost is at most the frequency of the other sign. -/
namespace Beavers.Small
open Classical

theorem Problem.set {F A L l} (s : Problem F A L) (a : l.1 ∈ L) :
    Problem (dropLit F l) (add (flip l) A) (L.erase l.1) :=
  s.step a l.2

theorem Problem.unset {F A L l} (s : Problem F A L) (a : l.1 ∈ L) :
    Problem (dropLit F (flip l)) (add l A) (L.erase l.1) := by
  have p := s.set (l := flip l) a
  rw [flip_flip] at p
  exact p

theorem ne_of_flip {l k : Lit} (h : k ≠ l) (g : k ≠ flip l) : k.1 ≠ l.1 := by
  obtain ⟨i,a⟩ := l
  obtain ⟨j,b⟩ := k
  cases a <;> cases b <;> simp [flip] at * <;> assumption

private theorem reduce_mem {l C D k} (h : reduce l D C k) :
    (C k ∧ k ≠ l) ∨ (D k ∧ k ≠ flip l) := by
  by_cases p : C l
  · obtain ⟨i,b⟩ := l
    cases b <;> simpa [reduce,resolve,flip,p,or_comm] using h
  · have c : C k := by simpa [reduce,p] using h
    exact Or.inl ⟨c,by rintro rfl; contradiction⟩

theorem Problem.elim {F A L l D} (s : Problem F A L) (a : l.1 ∈ L)
    (d : D ∈ F) (q : D (flip l)) (n : ¬ D l) (thin : ¬ Repeated F (flip l)) :
    Problem (eliminate l D F) A (L.erase l.1) where
  toState := state_elim s.toState ⟨s.free _ a _,s.free _ a _⟩ thin d q
  nd := s.nd.erase _
  free := fun j m => s.free j (List.mem_of_mem_erase m)
  scope := by
    intro E e k p
    obtain ⟨C,c,rfl⟩ := List.mem_map.mp e
    obtain ⟨m,t⟩ := in_drop.mp c
    rcases reduce_mem p with ⟨v,f⟩ | ⟨v,f⟩
    · have h := ne_of_flip f (by rintro rfl; contradiction)
      exact (s.scope C m k v).imp_right (List.mem_erase_of_ne h).mpr
    · have h := ne_of_flip (l := l) (by rintro rfl; contradiction) f
      exact (s.scope D d k v).imp_right (List.mem_erase_of_ne h).mpr

theorem bounded_elim {F A L l D H m k} (s : Problem F A L) (sub : F ⊆ H)
    (a : l.1 ∈ L) (d : D ∈ F) (q : D (flip l)) (n : ¬ D l)
    (thin : ¬ Repeated F (flip l)) (len : F.length ≤ m+1) (ih : Solves (L.length-1) m k) :
    Prove H A (k + freq F l) := by
  obtain ⟨G,r,p,g,h⟩ := derive_elim sub (sub d) q
  have lt := drop_one d q
  have z : (eliminate l D F).length ≤ m := by simp only [eliminate,List.length_map]; omega
  obtain ⟨J,t,C,u,c,b,w⟩ := ih (s.elim a d q n thin) g (List.length_erase_of_mem a) z
  have := freq_add F l
  exact ⟨J,r+t,C,p.trans u,c,b,by omega⟩

theorem short_one {C F A L} (s : Problem F A L) (c : C ∈ F) (v : Live A C)
    (w : (vars C L).length ≤ 1) : Short A C := by
  by_cases closed : Below C A
  · exact ⟨(0,true),fun j p => Or.inr (closed j p)⟩
  obtain ⟨l,p,n⟩ : ∃ l, C l ∧ ¬ A l :=
    byContradiction fun no => closed (fun l p => byContradiction fun n => no ⟨l,p,n⟩)
  have mem (k) (q : C k) (t : ¬ A k) : k.1 ∈ vars C L := by
    refine mem_vars.mpr ⟨(s.scope C c k q).resolve_left t,?_⟩
    obtain ⟨i,b⟩ := k
    cases b <;> simp [q]
  refine ⟨l,fun k q => ?_⟩
  by_cases h : A k
  · exact Or.inr h
  left
  apply byContradiction
  intro ne
  have nd : [k.1,l.1].Nodup := by simp [ne_of_flip ne (by rintro rfl; exact v.opposite p q)]
  have lt := nd.length_le_of_subset (show [k.1,l.1] ⊆ vars C L by
    simp [List.cons_subset,mem l p n,mem k q h])
  simp at lt; omega

theorem Live.branch {A C l} (v : Live A C) (f : Free A l) (n : ¬ C l) :
    Live (add (flip l) A) C := by
  obtain ⟨v,a,b⟩ := v
  obtain ⟨i,x⟩ := l
  refine ⟨setVar v i x,?_,?_⟩
  · rintro ⟨⟨j,t⟩,p,q⟩
    rcases p with eq | p
    · simp [flip] at eq
      obtain ⟨rfl,rfl⟩ := eq
      simp [setVar] at q
    · by_cases eq : j = i
      · subst j; simp [setVar] at q; subst t; exact f.1 p
      · exact a ⟨(j,t),p,by simpa [setVar,eq] using q⟩
  · rintro ⟨⟨j,t⟩,p,q⟩
    by_cases eq : j = i
    · subst j; simp [setVar] at q; subst t; exact n p
    · exact b ⟨(j,t),p,by simpa [setVar,eq] using q⟩

end Beavers.Small
