import Beavers.Excess

/-! If x occurs in two clauses, replace those occurrences by z
and add ¬z ∨ x. Here x may have either sign. This reduces the
degree of its variable by one while the degree of z is three. -/
namespace Beavers.Factor
open Classical Small

variable {F : CNF} {n m : Nat} {C D : Clause} {x : Lit}

private theorem separate_repeat (e : Eligible n m (add x C :: add x D :: F))
    (a : ¬ C x) (b : ¬ D x) (big : 3 < degree (add x C :: add x D :: F) x.1) :
    Step n m (add x C :: add x D :: F)
      (add (n,false) (add x empty) :: add (n,true) C :: add (n,true) D :: F) := by
  let G := add (n,false) (add x empty) :: add (n,true) C :: add (n,true) D :: F
  have u : x.1 < n := e.bound _ ⟨_,List.mem_cons_self,x.2,Or.inl rfl⟩
  have rest (l) (h : C l) : l.1 < n :=
    e.bound _ ⟨_,List.mem_cons_self,l.2,Or.inr h⟩
  have other (l) (h : D l) : l.1 < n :=
    e.bound _ ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,l.2,Or.inr h⟩
  have q (t) : ¬ C (n,t) := fun h => Nat.lt_irrefl _ (rest _ h)
  have r (t) : ¬ D (n,t) := fun h => Nat.lt_irrefl _ (other _ h)
  have fresh : ¬ Uses F n := fun ⟨E,d,t,h⟩ =>
    e.bound.absent (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ d)) t h
  have oneLt (l) (p : add x empty l) : l.1 < n := by
    rcases p with rfl | h
    · exact u
    exact False.elim h
  have ok : Eligible (n+1) (m+1) G := by
    apply eligible (pos := ⟨_,List.mem_cons_self,Or.inl rfl⟩)
    · have eq (E : Clause) (no : ∀ t, ¬ E (n,t)) :
          pull n (add x empty) (add (n,true) E) = add x E := by
        funext l
        obtain ⟨i,s⟩ := l
        by_cases t : i = n <;> simp [pull,add,empty,t,no] <;> grind
      rwa [List.map_cons,List.map_cons,pull_tail fresh,eq C q,eq D r]
    intro E d
    rcases List.mem_cons.mp d with rfl | d
    · simp [add,q]
    rcases List.mem_cons.mp d with rfl | d
    · simp [add,r]
    exact fun h => fresh ⟨_,d,false,h⟩
  have k : literalWidth (n+1) (add (n,false) (add x empty)) = 2 := by
    rw [width_fresh oneLt,width_add (C := empty) (fun _ h => False.elim h) u
      (by simp [empty]),width_empty]
  have e1 := width_add rest u a
  have e2 := width_add other u b
  have e3 := width_fresh rest true
  have e4 := width_fresh other true
  have old {l : Lit} (lt : l.1 < n) :
      freq (add x C :: add x D :: F) l = freq G l + (if l = x then 1 else 0) := by
    have d (r) : l ≠ (n,r) := fun eq => Nat.ne_of_lt lt (congrArg Prod.fst eq)
    by_cases lx : l = x
    · subst l; simp [G,freq_cons,add,empty,d,a,b]
    simp [G,freq_cons,add,empty,d,lx]
  have deg : degree G n = 3 := by
    have ne (s) : (n,s) ≠ x := fun t => Nat.ne_of_lt u (congrArg Prod.fst t.symm)
    simp [degree,G,freq_cons,add,empty,q,r,ne,freq_fresh fresh]
  have drop : degreeExcess n (add x C :: add x D :: F) = degreeExcess n G + 1 := by
    apply degreeExcess_drop u big
    · rw [degree,degree,old (l := (x.1,true)) u,old (l := (x.1,false)) u]
      obtain ⟨i,s⟩ := x
      cases s <;> simp <;> omega
    intro i p ne
    have no (s) : (i,s) ≠ x := fun eq => ne (congrArg Prod.fst eq)
    rw [degree,degree,old (l := (i,true)) p,old (l := (i,false)) p]
    simp [no]
  refine ⟨ok,?_,?_,?_⟩
  · simp only [literalCount_cons,old_count fresh]
    omega
  · simp only [excess,widthExcess_cons,old_widthExcess fresh,degreeExcess_succ]
    change _ = _ + (degreeExcess n G + (degree G n - 3)) + 1
    rw [drop,deg]
    omega
  intro j p
  let H := gates x x n ++ (add x C :: add x D :: F)
  have gate : clause [(n,true),negate x] ∈ H := by simp [H,gates]
  have first : Derive H (add (n,true) C :: H) 1 0 :=
    replace Derive.start (by simp [H]) gate (Nat.ne_of_lt u) a
  have second := replace (C := D) first (by simp [H])
    (List.mem_cons_of_mem _ gate) (Nat.ne_of_lt u) b
  apply transfer e.bound ok u u second _ p
  have eq : add (n,false) (add x empty) = clause [(n,false),x,x] := by
    funext l; simp [add,empty,clause]
  unfold G
  rw [eq]
  simp [List.cons_subset,H,gates]
  repeat' apply List.subset_cons_of_subset
  exact List.Subset.refl _

private theorem two_occurrences (t : 2 ≤ freq F x) :
    ∃ C D G, F.Perm (C :: D :: G) ∧ C x ∧ D x := by
  obtain ⟨C,c,h⟩ := occurs_iff.mpr (by omega : 0 < freq F x)
  have p := List.perm_cons_erase c
  have q : freq F x = freq (C :: F.erase C) x := (p.filter _).length_eq
  rw [freq_cons,ite_eq_left h] at q
  obtain ⟨D,d,g⟩ := occurs_iff.mpr (by omega : 0 < freq (F.erase C) x)
  exact ⟨C,D,_,p.trans ((List.perm_cons_erase d).cons _),h,g⟩

private theorem peel (p : C x) : ∃ D, C = add x D ∧ ¬ D x := by
  refine ⟨fun l => C l ∧ l ≠ x,?_,by simp⟩
  funext l
  simp only [add]
  grind

theorem split_degree_named (e : Eligible n m F) {i} (big : 3 < degree F i) :
    ∃ x C D H, F.Perm (add x C :: add x D :: H) ∧ ¬ C x ∧ ¬ D x ∧
      Step n m F (add (n,false) (add x empty) :: add (n,true) C :: add (n,true) D :: H) := by
  have sign : ∃ s, 2 ≤ freq F (i,s) := by
    unfold degree at big
    by_cases p : 2 ≤ freq F (i,true)
    · exact ⟨true,p⟩
    exact ⟨false,by omega⟩
  obtain ⟨s,a⟩ := sign
  obtain ⟨C,D,H,p,c,d⟩ := two_occurrences a
  obtain ⟨U,rfl,u⟩ := peel c
  obtain ⟨V,rfl,v⟩ := peel d
  rw [degree_perm p] at big
  exact ⟨_,_,_,_,p,u,v,(separate_repeat (e.perm p) u v big).perm p⟩

theorem split_degree (e : Eligible n m F) {i} (big : 3 < degree F i) :
    ∃ G, Step n m F G := by
  obtain ⟨_,_,_,_,_,_,_,t⟩ := split_degree_named e big
  exact ⟨_,t⟩

end Beavers.Factor
