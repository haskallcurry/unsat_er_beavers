import Beavers.Excess

/-! Replace x ∨ y ∨ C by ¬z ∨ x ∨ y and z ∨ C. The two
occurrences of z cost two extra input literals. -/
namespace Beavers.Factor
open Classical Small

variable {F : CNF} {n m : Nat} {C : Clause} {x y : Lit}

private def pair (x y : Lit) := add x (add y empty)

private theorem separate_pair (e : Eligible n m (add x (add y C) :: F))
    (ne : x ≠ y) (a : ¬ C x) (b : ¬ C y) (big : 3 < literalWidth n (add x (add y C))) :
    Step n m (add x (add y C) :: F)
      (add (n,false) (pair x y) :: add (n,true) C :: F) := by
  let G := add (n,false) (pair x y) :: add (n,true) C :: F
  have bound {l} (h : add x (add y C) l) : l.1 < n :=
    e.bound _ ⟨_,List.mem_cons_self,l.2,h⟩
  have u := bound (l := x) (Or.inl rfl)
  have v := bound (l := y) (Or.inr (Or.inl rfl))
  have rest (l) (h : C l) : l.1 < n := bound (Or.inr (Or.inr h))
  have q (t) : ¬ C (n,t) := fun h => Nat.lt_irrefl _ (rest _ h)
  have fresh : ¬ Uses F n := fun ⟨D,d,t,h⟩ =>
    e.bound.absent (List.mem_cons_of_mem _ d) t h
  have xy (l) (p : pair x y l) : l.1 < n := by
    rcases p with rfl | rfl | h
    · exact u
    · exact v
    exact False.elim h
  have ok : Eligible (n+1) (m+1) G := by
    apply eligible (pos := ⟨_,List.mem_cons_self,Or.inl rfl⟩)
    · have eq : pull n (pair x y) (add (n,true) C) = add x (add y C) := by
        funext l
        obtain ⟨i,s⟩ := l
        by_cases t : i = n <;> simp [pull,add,pair,empty,t,q] <;> grind
      rwa [List.map_cons,pull_tail fresh,eq]
    intro D d
    rcases List.mem_cons.mp d with rfl | f
    · simp [add,q]
    exact fun h => fresh ⟨_,f,false,h⟩
  have e1 : literalWidth n (add x (add y C)) = literalWidth n C + 2 := by
    rw [width_add (fun _ t => bound (Or.inr t)) u (by simp [add,ne,a]),
      width_add rest v b]
  have e2 : literalWidth (n+1) (add (n,false) (pair x y)) = 3 := by
    rw [width_fresh xy]
    have small (l) (h : add y empty l) : l.1 < n := xy _ (Or.inr h)
    unfold pair
    rw [width_add small u (by simp [add,empty,ne]),
      width_add (C := empty) (fun _ h => False.elim h) v (by simp [empty]),width_empty]
  have e3 := width_fresh rest true
  have old {l : Lit} (lt : l.1 < n) :
      freq G l = freq (add x (add y C) :: F) l := by
    have d (r) : l ≠ (n,r) := fun eq => Nat.ne_of_lt lt (congrArg Prod.fst eq)
    simp only [G,freq_cons,pair,add,empty,d,false_or,or_false]
    by_cases lx : l = x
    · subst l; simp [a]
    by_cases ly : l = y
    · subst l; simp [b]
    simp [lx,ly]
  have deg : degree G n = 2 := by
    have no (s) : ¬ pair x y (n,s) := fun h => Nat.lt_irrefl _ (xy _ h)
    simp [degree,G,freq_cons,add,q,no,freq_fresh fresh]
  have same := degreeExcess_congr (F := G) (G := add x (add y C) :: F) (n := n) (by
    intro i p
    rw [degree,degree,old (l := (i,true)) p,old (l := (i,false)) p])
  refine ⟨ok,?_,?_,?_⟩
  · rw [literalCount_cons,literalCount_cons,literalCount_cons,old_count fresh,e1,e2,e3]
    omega
  · simp only [excess,widthExcess_cons,old_widthExcess fresh,degreeExcess_succ]
    change _ = _ + (degreeExcess n G + (degree G n - 3)) + 1
    rw [same,deg]
    omega
  intro k p
  let H := gates x y n ++ (add x (add y C) :: F)
  have gate1 : clause [(n,true),negate x] ∈ H := by simp [H,gates]
  have gate2 : clause [(n,true),negate y] ∈ H := by simp [H,gates]
  have first : Derive H (add (n,true) (add y C) :: H) 1 0 :=
    replace Derive.start (by simp [H]) gate1 (Nat.ne_of_lt u) (by simp [add,ne,a])
  have second := replace (C := add (n,true) C) first
    (by rw [swap y]; exact List.mem_cons_self)
    (List.mem_cons_of_mem _ gate2) (Nat.ne_of_lt v)
    (by simp [add,b,show y ≠ (n,true) from fun e => Nat.ne_of_lt v (congrArg Prod.fst e)])
  rw [dup] at second
  apply transfer e.bound ok u v second _ p
  unfold G
  rw [show pair x y = clause [x,y] by rw [pair,one,cons],cons]
  simp [List.cons_subset,H,gates]
  repeat' apply List.subset_cons_of_subset
  exact List.Subset.refl _

theorem split_width (e : Eligible n m F) (c : C ∈ F) (big : 3 < literalWidth n C) :
    ∃ G, Step n m F G := by
  obtain ⟨L,nd,_,rfl,size⟩ := literalWidth_list (C := C) (n := n)
    (fun l h => e.bound _ ⟨_,c,l.2,h⟩)
  have p := List.perm_cons_erase c
  have t := e.perm p
  cases L with
  | nil => simp at size; omega
  | cons x L =>
    cases L with
    | nil => simp at size; omega
    | cons y L =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp nd
      have ⟨ne,q⟩ := not_or.mp (mt List.mem_cons.mpr a)
      have d := (List.nodup_cons.mp b).1
      have eq : clause (x :: y :: L) = add x (add y (clause L)) := by rw [cons y,cons]
      rw [eq] at t big p
      exact ⟨_,(separate_pair t ne q d big).perm p⟩

end Beavers.Factor
