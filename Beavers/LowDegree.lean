import Beavers.Singular

/-! Useful reductions when a split removes all but four clauses, or
when eliminating a singular variable would leave another one. -/
namespace Beavers.Small
open Classical

private theorem covers_four {G A j} (len : G.length ≤ 4) (live : ∀ C ∈ G, Live A C)
    (x : Repeated G j) (y : Repeated G (flip j)) :
    ∀ C ∈ G, C j ∨ C (flip j) := by
  intro C c
  by_cases p : C j
  · exact Or.inl p
  right
  apply byContradiction
  intro n
  obtain ⟨D,d,E,e,ne,a,b⟩ := y
  have v : ¬ D j := fun r => (live D d).opposite r a
  have w : ¬ E j := fun r => (live E e).opposite r b
  have cd : C ≠ D := by rintro rfl; contradiction
  have ce : C ≠ E := by rintro rfl; contradiction
  have nd : [C,D,E].Nodup := by simp [cd,ce,ne]
  have lt := nd.length_le_of_subset (show [C,D,E] ⊆ dropLit G j by
    simp [List.cons_subset,c,d,e,p,v,w])
  have := x.drop
  simp at lt; omega

/-- If the short branch has no unit, it is a four-clause problem with a
balanced pivot. One of its two sides avoids the sole clause dependent
on the previous split, so it also works without that split. -/
theorem four_branch {F A l m} (s : State F A) (live : ∀ C ∈ F, Live A C)
    (f : Free A l) (thin : ¬ Repeated F (flip l)) (len : F.length ≤ m+2)
    (short : (dropLit F l).length ≤ 4) (no : ¬ HasUnit (dropLit F l) (add (flip l) A)) :
    Prove F A (cap m+2) := by
  have b := s.branch f
  obtain ⟨k,a,x,y⟩ := balanced b short no
  have pick : ∃ j, Free (add (flip l) A) j ∧ Repeated (dropLit F l) j ∧
      Repeated (dropLit F l) (flip j) ∧ ∀ C ∈ dropLit (dropLit F l) j, ¬ C (flip l) := by
    by_cases ok : ∀ C ∈ dropLit (dropLit F l) k, ¬ C (flip l)
    · exact ⟨k,a,x,y,ok⟩
    refine ⟨flip k,free_flip a,y,by rwa [flip_flip],?_⟩
    intro C c p
    have d := (in_drop.mp c).1
    have cp := (covers_four short (fun X t => live X (drop_sub t)) x y C d).resolve_right
      (in_drop.mp c).2
    exact ok fun D e q => thin ⟨C,drop_sub d,D,drop_sub (drop_sub e),
      by rintro rfl; exact (in_drop.mp e).2 cp,p,q⟩
  obtain ⟨j,g,p,q,clean⟩ := pick
  have z := b.branch g
  have swap : add (flip j) (add (flip l) A) = add (flip l) (add (flip j) A) := by
    funext r; simp [add,or_left_comm]
  rw [swap] at z
  have lf : Free (add (flip j) A) l := by
    constructor
    · rintro (eq | h)
      · exact g.1 (Or.inl (by rw [eq,flip_flip]))
      · exact f.1 h
    · rintro (eq | h)
      · exact g.2 (Or.inl eq.symm)
      · exact f.2 h
  have jf : Free A j := ⟨fun u => g.1 (Or.inr u),fun u => g.2 (Or.inr u)⟩
  have := p.drop
  have := (q.mono drop_sub).drop
  exact split (by_clauses m (s.other jf) drop_sub (by omega))
    (by_clauses 2 (forget z lf clean) (List.Subset.trans drop_sub drop_sub) (by omega))
    (by change _ + 1 + 1 ≤ _; omega)

private theorem from_reduce {l D C k} (h : reduce l D C k) : C k ∨ C l ∧ D k := by
  by_cases p : C l
  · obtain ⟨i,b⟩ := l
    cases b <;> simp [reduce,resolve,p] at h ⊢ <;> grind
  · exact Or.inl (by simpa [reduce,p] using h)

theorem elim_not_more {F l D k} (n : ¬ D k) :
    freq (eliminate l D F) k ≤ freq F k := by
  induction F with
  | nil => simp [freq,eliminate,dropLit]
  | cons C F ih =>
    have u : reduce l D C k → C k :=
      fun h => (from_reduce h).resolve_right (fun p => n p.2)
    by_cases q : C (flip l) <;> by_cases p : C k <;> by_cases a : reduce l D C k <;>
      simp [freq,eliminate,dropLit,q,p,a] at ih u ⊢ <;> omega

private theorem elim_freq {F l D k} (all : ∀ C ∈ F, C (flip l) → C k) :
    freq (eliminate l D F) k + freq F (flip l) ≤ freq F k + freq F l := by
  induction F with
  | nil => simp [freq,eliminate,dropLit]
  | cons C F ih =>
    have t := ih (fun X x => all X (List.mem_cons_of_mem _ x))
    have v := all C List.mem_cons_self
    have u : reduce l D C k → C k ∨ C l := fun h => (from_reduce h).imp_right And.left
    by_cases q : C (flip l) <;> by_cases p : C k <;> by_cases a : C l <;>
      by_cases b : reduce l D C k <;>
      simp [freq,eliminate,dropLit,q,p,a,b] at t u v ⊢ <;> omega

theorem elim_once {F l D} (d : D ∈ F) (q : D (flip l))
    (one : freq F (flip l) = 1) (other : freq F l = 1) (k) :
    freq (eliminate l D F) k ≤ freq F k := by
  by_cases p : D k
  · have all (C) (c : C ∈ F) (h : C (flip l)) : C k := by
      by_cases e : C = D
      · exact e.symm ▸ p
      have := Repeated.two (show Repeated F (flip l) from ⟨C,c,D,d,e,h,q⟩)
      omega
    have := elim_freq (D := D) all
    omega
  · exact elim_not_more p

theorem Core.five {F A L l} (s : Core F A L) (a : l.1 ∈ L) (len : F.length ≤ 5)
    (few : freq F l ≤ 1) : Prove F A 4 := by
  exact five_sparse s.toState (List.Subset.refl _) len
    (l := flip l) ⟨s.free _ a _,s.free _ a _⟩ (s.occurs a)
    (by rw [flip_flip]; intro p; have := p.two; omega)

theorem by_elim {F A l D k} (d : D ∈ F) (q : D (flip l))
    (p : Prove (eliminate l D F) A k) : Prove F A (k + freq F l) := by
  obtain ⟨G,r,t,g,h⟩ := derive_elim (List.Subset.refl F) d q
  obtain ⟨J,j,C,u,c,b,w⟩ := in_larger p g
  have := freq_add F l
  exact ⟨J,r+j,C,t.trans u,c,b,by omega⟩

private theorem singular_six {F A L l} (s : Core F A L) (a : l.1 ∈ L) (len : F.length ≤ 6)
    (one : freq F (flip l) = 1) : Prove F A 6 := by
  have f : Free A l := ⟨s.free _ a _,s.free _ a _⟩
  have b := s.toState.branch f
  have i := freq_add F l
  have t := freq_add F (flip l)
  have thin : ¬ Repeated F (flip l) := fun r => by have := r.two; omega
  by_cases unit : HasUnit F A
  · exact unit_cap (m := 5) s.toState (List.Subset.refl _) unit len
  by_cases cheap : freq F l ≤ 1
  · obtain ⟨D,d,q⟩ := s.occurs (l := flip l) a
    exact cheap_elim (m := 5) (t := 1) s.toState (List.Subset.refl _) f d q thin (by omega) len
  by_cases sh : HasUnit (dropLit F l) (add (flip l) A)
  · obtain ⟨j,jf,z,lz,old,D,d,q,p,nj⟩ := follow drop_sub unit f b thin sh
    have m := (s.scope D d j p).resolve_left jf.1
    have := occurs_iff.mp (s.occurs (l := flip j) m)
    have := freq_add F (flip j)
    by_cases small : (dropLit F l).length ≤ 3
    · exact split (unit_cap (m := 4) (s.toState.other jf) drop_sub old (by omega))
        (by_clauses 2 z (List.Subset.trans drop_sub drop_sub) (by omega)) (by decide)
    by_cases many : 2 ≤ freq F (flip j)
    · exact split (unit_cap (m := 3) (s.toState.other jf) drop_sub old (by omega))
        (by_clauses 3 z (List.Subset.trans drop_sub drop_sub) (by omega)) (by decide)
    have h := s.elim a d q one
    have ne : j.1 ≠ l.1 :=
      ne_of_flip (by rintro rfl; exact (s.live D d).opposite p q)
        nj
    have low := elim_not_more (F := F) (l := l) ((s.live D d).opposite p)
    have u := h.five (l := flip j) ((List.mem_erase_of_ne ne).mpr m)
      (by simp only [eliminate,List.length_map]; omega) (by omega)
    exact (by_elim d q u).mono (by omega)
  · exact (four_branch (m := 4) s.toState s.live f thin len (by omega) sh).mono (by decide)

/-- Every active literal in a six-clause core requiring seven steps
has exactly two occurrences. -/
theorem Core.six_regular {F A L} (s : Core F A L) (len : F.length ≤ 6) (hard : ¬ Prove F A 6)
    (l : Lit) (a : l.1 ∈ L) : freq F l = 2 := by
  have lo (j : Lit) (m : j.1 ∈ L) : 2 ≤ freq F j := by
    have := occurs_iff.mp (s.occurs (l := j) m)
    by_cases one : freq F j = 1
    · exact False.elim (hard (singular_six (l := flip j) s m len (by rw [flip_flip]; exact one)))
    omega
  have x := lo l a
  have y := lo (flip l) a
  by_cases big : 3 ≤ freq F l
  · have := freq_add F l
    have := freq_add F (flip l)
    have f : Free A l := ⟨s.free _ a _,s.free _ a _⟩
    exact False.elim (hard (split (by_clauses 4 (s.toState.other f) drop_sub (by omega))
      (by_clauses 3 (s.toState.branch f) drop_sub (by omega)) (by decide)))
  omega

end Beavers.Small
