import Beavers.Structure

/-! In a saturated formula, the clause with a unique occurrence of a
literal shares its other literals with every opposite occurrence. -/
namespace Beavers.Small
open Classical

theorem Core.contains_unique {F A L l k} (s : Core F A L) (sat : Saturated F A L)
    (a : l.1 ∈ L) (b : k.1 ∈ L) (ne : l.1 ≠ k.1) (u : ∀ C ∈ F, C l → C k)
    (eq : degree F l.1 = freq F k) :
    ∀ C ∈ F, C k → C l ∨ C (flip l) := by
  have v := s.shared sat a b ne u
  have e : (F.filter fun C => decide (C l ∨ C (flip l))).length = degree F l.1 := by
    rw [degree_eq F l]
    have aux (G : CNF) (live : ∀ C ∈ G, Live A C) :
        (G.filter fun C => decide (C l ∨ C (flip l))).length = freq G l + freq G (flip l) := by
      induction G with
      | nil => simp [freq]
      | cons C G ih =>
        have t := ih (fun D d => live D (List.mem_cons_of_mem _ d))
        have no : C l → ¬ C (flip l) := (live C List.mem_cons_self).opposite
        by_cases p : C l <;> by_cases q : C (flip l) <;>
          simp [freq,p,q] at t no ⊢ <;> omega
    exact aux _ s.live
  have sub : (F.filter fun C => decide (C l ∨ C (flip l))) ⊆ F.filter fun C => decide (C k) := by
    intro C c
    obtain ⟨m,p⟩ := List.mem_filter.mp c
    exact List.mem_filter.mpr ⟨m,decide_eq_true ((of_decide_eq_true p).elim (u C m) (v C m))⟩
  intro C c p
  apply byContradiction
  intro n
  let T := F.filter fun D => decide (D l ∨ D (flip l))
  have miss : C ∉ T := by simp [T,n]
  have lt := (List.nodup_cons.mpr ⟨miss,s.nodup.sublist List.filter_sublist⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨List.mem_filter.mpr ⟨c,decide_eq_true p⟩,sub⟩)
  change T.length+1 ≤ freq F k at lt
  change T.length = _ at e
  omega

theorem Core.distinct {F A L l k} (s : Core F A L) (sat : Saturated F A L)
    (a : l.1 ∈ L) (b : k.1 ∈ L) (u : ∀ C ∈ F, C l → C k)
    (v : ∀ C ∈ F, C k → C l) : l = k := by
  by_cases ne : l.1 = k.1
  · obtain ⟨C,c,p⟩ := s.occurs (l := l) a
    exact byContradiction (fun n => ne_of_flip n
      (by rintro rfl; exact (s.live C c).opposite (u C c p) p) ne)
  have := s.shared_degree sat a b ne u
  rw [degree_eq F l] at this
  have := freq_mono v
  have := occurs_iff.mp (s.occurs (l := flip l) a)
  omega

theorem exists_max_nat {P : Nat → Prop} {m} (ex : ∃ t, P t) (b : ∀ t, P t → t ≤ m) :
    ∃ t, P t ∧ ∀ u, P u → u ≤ t := by
  induction m with
  | zero =>
    obtain ⟨t,p⟩ := ex
    exact ⟨t,p,fun u q => Nat.le_trans (b u q) (Nat.zero_le t)⟩
  | succ m ih =>
    by_cases h : P (m+1)
    · exact ⟨_,h,b⟩
    apply ih
    intro u p
    have := b u p
    have : u ≠ m+1 := by rintro rfl; contradiction
    omega

/-- Choose a singular variable of maximum degree. Its main clause
has a second literal k. The opposite sign of k cannot be singular.
If k occurs just as often as the variable, the main clause can be
chosen binary unless another literal occurs even more often. -/
theorem Core.singular_pivot {F A L} (s : Core F A L) (sat : Saturated F A L)
    (no : ¬ HasUnit F A) (sing : ¬ Full F L) :
    ∃ l k : Lit, ∃ C ∈ F, l.1 ∈ L ∧ k.1 ∈ L ∧ l.1 ≠ k.1 ∧
      C l ∧ C k ∧ freq F l = 1 ∧ 2 ≤ freq F (flip k) ∧ degree F l.1 ≤ freq F k ∧
      (degree F l.1 = freq F k → Below C (add l (add k A))) := by
  let P (t : Nat) := ∃ l : Lit, l.1 ∈ L ∧ freq F l = 1 ∧ freq F (flip l) = t
  have ex : ∃ t, P t := by
    apply byContradiction
    intro n
    apply sing
    intro l a
    have := occurs_iff.mp (s.occurs (l := l) a)
    have h : freq F l ≠ 1 := fun e => n ⟨_,l,a,e,rfl⟩
    omega
  obtain ⟨_,⟨l,a,one,rfl⟩,max⟩ := exists_max_nat (P := P) (m := F.length) ex
    (by rintro _ ⟨j,_,_,rfl⟩; have := freq_add F (flip j); omega)
  obtain ⟨C,c,p⟩ := s.occurs (l := l) a
  let Q (t : Nat) := ∃ k : Lit, k.1 ∈ L ∧ l.1 ≠ k.1 ∧ C k ∧ freq F k = t
  have ex' : ∃ t, Q t := by
    apply byContradiction
    intro n
    apply no
    refine ⟨C,c,s.live C c,l,?_⟩
    intro k q
    by_cases eq : k = l
    · exact Or.inl eq
    have ne := ne_of_flip eq (by rintro rfl; exact (s.live C c).opposite p q)
    exact Or.inr ((s.scope C c k q).resolve_right (fun b => n ⟨_,k,b,Ne.symm ne,q,rfl⟩))
  obtain ⟨_,⟨k,b,ne,q,rfl⟩,top⟩ := exists_max_nat (P := Q) (m := F.length) ex'
    (by rintro _ ⟨j,_,_,_,rfl⟩; have := freq_add F j; omega)
  have sub {j} (r : C j) (D) (d : D ∈ F) (v : D l) : D j :=
    (eq_of_once (Nat.le_of_eq one) c d p v) ▸ r
  have ge := s.shared_degree sat a b ne (sub q)
  refine ⟨l,k,C,c,a,b,ne,p,q,one,?_,ge,?_⟩
  · have := occurs_iff.mp (s.occurs (l := flip k) b)
    by_cases e : freq F (flip k) = 1
    · have h := max (freq F k) ⟨flip k,b,e,by rw [flip_flip]⟩
      rw [degree_eq F l] at ge; omega
    omega
  intro eq j r
  by_cases y : j = l
  · exact Or.inl y
  have jl := ne_of_flip y (by rintro rfl; exact (s.live C c).opposite p r)
  rcases s.scope C c j r with t | m
  · exact Or.inr (Or.inr t)
  have le := top _ ⟨j,m,Ne.symm jl,r,rfl⟩
  have h := s.shared_degree sat a m (Ne.symm jl) (sub r)
  have u := s.contains_unique sat a m (Ne.symm jl) (sub r) (by omega)
  have v := s.contains_unique sat a b ne (sub q) eq
  have inc {x} (mx : x.1 ∈ L) (nx : l.1 ≠ x.1) (rx : C x) (D) (d : D ∈ F)
      (z : D l ∨ D (flip l)) : D x :=
    z.elim (sub rx D d) (s.shared sat a mx nx (sub rx) D d)
  exact Or.inr (Or.inl (s.distinct sat m b (fun D d z => inc b ne q D d (u D d z))
    (fun D d z => inc m (Ne.symm jl) r D d (v D d z))))

end Beavers.Small
