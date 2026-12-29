import Beavers.EightUpper

/-! Occurrences and small clauses in saturated minimally unsatisfiable formulas. -/
namespace Beavers.Small
open Classical

theorem Below.swap {C A l k} (h : Below C (add l (add k A))) : Below C (add k (add l A)) :=
  fun i r => by simpa [add,or_left_comm] using h i r

theorem lit_mem {L : List Nat} {C : Clause} {l : Lit} (a : l.1 ∈ L) (p : C l) :
    l.1 ∈ vars C L := by
  refine mem_vars.mpr ⟨a,?_⟩
  obtain ⟨i,b⟩ := l
  cases b <;> simp [p]

theorem width_le {C A : Clause} {L : List Nat} (s : ∀ i ∈ L, ∀ b, ¬ A (i,b))
    {R : List Nat} (nd : L.Nodup)
    (sub : ∀ l, C l → l.1 ∈ R ∨ A l) : (vars C L).length ≤ R.length := by
  apply (nd.sublist List.filter_sublist).length_le_of_subset
  intro i m
  obtain ⟨a,p | p⟩ := mem_vars.mp m
  · exact (sub _ p).resolve_right (s _ a _)
  · exact (sub _ p).resolve_right (s _ a _)

theorem Core.width {F A L C} (s : Core F A L) (no : ¬ HasUnit F A) (c : C ∈ F) :
    2 ≤ (vars C L).length :=
  Nat.le_of_not_gt fun t => no ⟨C,c,s.live C c,short_one s.toProblem c (s.live C c) (by omega)⟩

theorem Core.binary_other {F A L C l} (s : Core F A L) (no : ¬ HasUnit F A)
    (a : l.1 ∈ L) (c : C ∈ F) (p : C l) (w : (vars C L).length ≤ 2) :
    ∃ k, k.1 ∈ L ∧ k.1 ≠ l.1 ∧ C k ∧ Below C (add k (add l A)) := by
  have v := s.live C c
  have m : C ∈ dropLit F (flip l) := in_drop.mpr ⟨c,v.opposite p⟩
  have live : Live (add l A) C := by
    obtain ⟨u,h,g⟩ := v
    refine ⟨u,?_,g⟩
    rintro ⟨j,rfl | t,q⟩
    · exact g ⟨_,p,q⟩
    · exact h ⟨_,t,q⟩
  have := shrink_vars (lit_mem a p) s.nd
  obtain ⟨k,b⟩ := short_one (s.toProblem.unset a) m live (by omega)
  have kp : C k := byContradiction fun n =>
    no ⟨C,c,v,l,fun x t => (b x t).resolve_left (by rintro rfl; contradiction)⟩
  have kn : ¬ add l A k := fun n =>
    no ⟨C,c,v,l,fun x t => (b x t).elim (fun e => e.symm ▸ n) id⟩
  have km := (s.scope C c k kp).resolve_left (fun t => kn (Or.inr t))
  exact ⟨k,km,ne_of_flip (fun e => kn (Or.inl e)) (by rintro rfl; exact v.opposite p kp),kp,b⟩

theorem Core.binary_below {F A L C k l} (s : Core F A L)
    (no : ¬ HasUnit F A) (c : C ∈ F) (w : (vars C L).length ≤ 2)
    (a : l.1 ∈ L) (p : C l) (b : k.1 ∈ L) (q : C k) (ne : k.1 ≠ l.1) :
    Below C (add k (add l A)) := by
  obtain ⟨j,_,_,_,t⟩ := s.binary_other no a c p w
  have eq := (t k q).resolve_right (by
    rintro (e | e)
    · exact ne (congrArg Prod.fst e)
    · exact s.free _ b _ e)
  rwa [eq]

theorem degree_eq (F : CNF) (l : Lit) : degree F l.1 = freq F l + freq F (flip l) := by
  obtain ⟨i,b⟩ := l
  cases b <;> simp [degree,flip,Nat.add_comm]

theorem freq_mono {F : CNF} {l k : Lit} (u : ∀ C ∈ F, C l → C k) : freq F l ≤ freq F k := by
  induction F with
  | nil => simp [freq]
  | cons C F ih =>
    have t := ih (fun D d => u D (List.mem_cons_of_mem _ d))
    have rel := u C List.mem_cons_self
    by_cases p : C l <;> by_cases q : C k <;> simp [freq,p,q] at t rel ⊢ <;> omega

theorem Core.second {F A L l} (s : Core F A L) (a : 2 ≤ freq F l) (C : Clause) :
    ∃ D ∈ F, D l ∧ C ≠ D := by
  apply byContradiction
  intro no
  have sub : (F.filter fun D => decide (D l)) ⊆ [C] := by
    intro D d
    obtain ⟨m,t⟩ := List.mem_filter.mp d
    exact List.mem_singleton.mpr (byContradiction fun n => no ⟨D,m,of_decide_eq_true t,Ne.symm n⟩)
  have u : freq F l ≤ 1 := (s.nodup.sublist List.filter_sublist).length_le_of_subset sub
  omega

theorem one_of_unique {F : CNF} {l : Lit} {C} (nd : F.Nodup)
    (u : ∀ D ∈ F, D l → D = C) : freq F l ≤ 1 := by
  apply (nd.sublist List.filter_sublist).length_le_of_subset (l₂ := [C])
  intro D d
  obtain ⟨m,t⟩ := List.mem_filter.mp d
  exact List.mem_singleton.mpr (u D m (of_decide_eq_true t))

theorem eq_of_once {F : CNF} {l : Lit} {C D} (one : freq F l ≤ 1)
    (c : C ∈ F) (d : D ∈ F) (p : C l) (q : D l) : C = D :=
  byContradiction fun n => by
    have := Repeated.two (show Repeated F l from ⟨C,c,D,d,n,p,q⟩)
    omega

theorem Core.unit_once {F A L C l} (s : Core F A L)
    (a : l.1 ∈ L) (c : C ∈ F) (t : Below C (add l A)) : freq F l = 1 := by
  have := occurs_iff.mp (s.occurs (l := l) a)
  have h : freq F l ≤ 1 := one_of_unique (C := C) s.nodup (by
    intro D d p
    exact (s.irredundant c d (fun x q => (t x q).elim
      (fun e => Or.inr (e.symm ▸ p)) Or.inl)).symm)
  omega

theorem Core.unit_step {F A L C l} (s : Core F A L)
    (a : l.1 ∈ L) (c : C ∈ F) (p : C l) (t : Below C (add l A)) :
    Core (dropLit F l) (add (flip l) A) (L.erase l.1) := by
  have one := s.unit_once a c t
  refine ⟨s.toProblem.set a,?_,?_⟩
  · intro G g z
    have new : State (C :: G) A := by
      refine ⟨s.valid,fun v q m => z.cover v ?_ (fun D d => m D (List.mem_cons_of_mem _ d))⟩
      obtain ⟨k,x,w⟩ := m C List.mem_cons_self
      have e := (t k x).resolve_right (fun y => q ⟨_,y,w⟩)
      subst k
      rintro ⟨j,rfl | y,u⟩
      · change v l.1 = !l.2 at u
        rw [w] at u
        cases e : l.2 <;> simp [e] at u
      · exact q ⟨_,y,u⟩
    have := s.minimal _ (List.cons_subset.mpr ⟨c,List.Subset.trans g drop_sub⟩) new
    have := freq_add F l
    rw [List.length_cons] at *
    omega
  · intro i b
    have ne : i ≠ l.1 := by rintro rfl; exact s.nd.not_mem_erase b
    have m := List.mem_of_mem_erase b
    obtain ⟨D,d,u,r⟩ := s.active _ m
    refine ⟨D,in_drop.mpr ⟨d,fun v => ?_⟩,u,r⟩
    have eq := eq_of_once (Nat.le_of_eq one) c d p v
    subst D
    exact ne (congrArg Prod.fst ((t _ r).resolve_right (s.free i m u)))

theorem Core.project {F A L} (s : Problem F A L) (min : Minimal F A) :
    ∃ K : List Nat, K ⊆ L ∧ K.length ≤ L.length ∧ Core F A K := by
  let K := L.filter fun i => decide (Uses F i)
  have sub : K ⊆ L := List.filter_sublist.subset
  refine ⟨K,sub,List.length_filter_le ..,
    ⟨s.toState,s.nd.sublist List.filter_sublist,fun i a => s.free i (sub a),?_⟩,min,?_⟩
  · intro C c l p
    exact (s.scope C c l p).imp_right fun a =>
      List.mem_filter.mpr ⟨a,decide_eq_true ⟨C,c,l.2,p⟩⟩
  · exact fun i a => of_decide_eq_true (List.mem_filter.mp a).2

/-- Setting the second literal of a binary false leaves a unit.
In a minimal restriction there cannot be a second copy of this unit. -/
theorem Core.companion {F A L C D l k} (s : Core F A L) (sat : Saturated F A L)
    (a : k.1 ∈ L) (c : C ∈ F) (d : D ∈ F) (ne : C ≠ D)
    (p : C k) (t : Below C (add k (add l A))) (q : D l) : D (flip k) := by
  apply byContradiction
  intro n
  have h := sat (flip k) a
  rw [flip_flip] at h
  obtain ⟨_,_,_,z⟩ := Core.project (s.toProblem.unset a) h
  apply ne
  apply z.irredundant (in_drop.mpr ⟨c,(s.live C c).opposite p⟩) (in_drop.mpr ⟨d,n⟩)
  intro x r
  rcases t x r with rfl | rfl | u
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr q
  · exact Or.inl (Or.inr u)

/-- If setting k true removes every l, it removes every opposite l
as well. Otherwise a minimal restriction would have a pure literal. -/
theorem Core.shared {F A L l k} (s : Core F A L) (sat : Saturated F A L)
    (a : l.1 ∈ L) (b : k.1 ∈ L) (ne : l.1 ≠ k.1) (u : ∀ C ∈ F, C l → C k) :
    ∀ C ∈ F, C (flip l) → C k := by
  intro C c p
  apply byContradiction
  intro n
  obtain ⟨_,_,_,z⟩ := Core.project (s.toProblem.set b) (sat k b)
  have m := (z.scope C (in_drop.mpr ⟨c,n⟩) _ p).resolve_left (by
    rintro (e | e)
    · have t := congrArg Prod.fst e; exact ne t
    · exact s.free _ a _ e)
  obtain ⟨D,d,q⟩ := z.occurs (l := l) m
  exact (in_drop.mp d).2 (u D (drop_sub d) q)

theorem Core.shared_degree {F A L l k} (s : Core F A L) (sat : Saturated F A L)
    (a : l.1 ∈ L) (b : k.1 ∈ L) (ne : l.1 ≠ k.1) (u : ∀ C ∈ F, C l → C k) :
    degree F l.1 ≤ freq F k := by
  have h := s.shared sat a b ne u
  have z : ¬ Uses (dropLit F k) l.1 := by
    rintro ⟨C,c,r,p⟩
    have e : (l.1,r) = l ∨ (l.1,r) = flip l := by
      obtain ⟨i,v⟩ := l; cases v <;> cases r <;> simp [flip]
    exact (in_drop.mp c).2 (e.elim (fun t => u C (drop_sub c) (t ▸ p))
      (fun t => h C (drop_sub c) (t ▸ p)))
  have := degree_drop s.live k l.1
  rw [← degree_pos] at z
  omega

theorem freq_cross (F : CNF) (l k : Lit) :
    freq (dropLit F l) k + freq F l = freq (dropLit F k) l + freq F k := by
  have e : dropLit (dropLit F l) k = dropLit (dropLit F k) l := by
    simp [dropLit,List.filter_filter,Bool.and_comm]
  have := freq_add F l
  have := freq_add F k
  have := freq_add (dropLit F l) k
  have u := freq_add (dropLit F k) l
  rw [← e] at u; omega

theorem Core.binary_loss {F A L l k C} (s : Core F A L) (sat : Saturated F A L)
    (b : k.1 ∈ L) (c : C ∈ F) (q : C k) (t : Below C (add k (add l A))) :
    freq (dropLit F l) (flip k) + freq F l ≤ freq F (flip k) + 1 := by
  have le : freq (dropLit F (flip k)) l ≤ 1 :=
    one_of_unique (C := C) (s.nodup.sublist List.filter_sublist) (by
      intro D d p
      exact byContradiction fun n => (in_drop.mp d).2
        (s.companion sat b c (drop_sub d) (Ne.symm n) q t p))
  rw [freq_cross]; omega

end Beavers.Small
