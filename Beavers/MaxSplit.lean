import Beavers.Expansion
import Beavers.CoverBasis

/-! A most frequent literal can lose variables when set true. If
the number lost is as large as allowed by expansion, the split
separates the two subproblems completely. -/
namespace Beavers.Small
open Classical

namespace Expansion
variable {F : CNF} {A : Clause} {L : List Nat} {l : Lit} {K T : List Nat}

/-- Variables in T occur only in clauses containing l. Each of the
other variables except the pivot occurs in the restriction on K. -/
structure Side (F A) (L : List Nat) (l : Lit) (K T : List Nat) : Prop where
  core : Core (dropLit F l) (add (flip l) A) K
  small : K ⊆ L.erase l.1
  sub : T ⊆ L.erase l.1
  nd : T.Nodup
  sep : ∀ i ∈ K, i ∉ T
  sum : K.length + T.length + 1 = L.length
  hit : ∀ C ∈ F, Touch T C → C l

theorem side (s : Core F A L) (sat : Saturated F A L) (a : l.1 ∈ L) :
    ∃ K T, Side F A L l K T := by
  have t := s.toProblem.set a
  obtain ⟨K,b,_,g⟩ := Core.project t (sat l a)
  let T := (L.erase l.1).filter fun i => decide (i ∉ K)
  have size : K.length + T.length = (L.erase l.1).length := size_diff t.nd g.nd b
  refine ⟨K,T,g,b,List.filter_sublist.subset,t.nd.sublist List.filter_sublist,?_,?_,?_⟩
  · intro i x y
    exact of_decide_eq_true (List.mem_filter.mp y).2 x
  · rw [size,List.length_erase_of_mem a]
    have := List.length_pos_of_mem a
    omega
  intro C c h
  obtain ⟨j,p,m⟩ := h
  obtain ⟨v,q⟩ := List.mem_filter.mp m
  exact byContradiction fun n => of_decide_eq_true q ((g.scope C (in_drop.mpr ⟨c,n⟩) _ p).resolve_left
    (t.free _ v _))

variable (s : Core F A L) (sat : Saturated F A L) (a : l.1 ∈ L)
  (z : Side F A L l K T)

namespace Side
include s z

theorem count (high : ∀ i ∈ L, 4 ≤ degree F i) (pos : 0 < T.length) :
    T.length + 2 ≤ freq F l ∧
    (freq F l ≤ T.length+2 → Core (cut F T) empty T ∧ ∀ C ∈ F, C l → Touch T C) := by
  let H := F.filter fun C => decide (Touch T C)
  let G := F.filter fun C => decide (C l)
  have e : (cut F T).length = H.length := List.length_map _
  have sub : H ⊆ G := by
    intro C c
    obtain ⟨m,p⟩ := List.mem_filter.mp c
    exact List.mem_filter.mpr ⟨m,decide_eq_true (z.hit C m (of_decide_eq_true p))⟩
  have nd : H.Nodup := s.nodup.sublist List.filter_sublist
  have le : H.length ≤ freq F l := nd.length_le_of_subset sub
  have b := expand s high z.nd (List.Subset.trans z.sub List.erase_subset) pos
  refine ⟨by omega,fun t => ⟨b.2 (by omega),?_⟩⟩
  intro C c p
  apply byContradiction
  intro no
  have miss : C ∉ H := by simp [H,no]
  have lt : (C :: H).length ≤ freq F l := (List.nodup_cons.mpr ⟨miss,nd⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨List.mem_filter.mpr ⟨c,decide_eq_true p⟩,sub⟩)
  rw [List.length_cons] at lt
  omega

variable (proj : Core (cut F T) empty T) (all : ∀ C ∈ F, C l → Touch T C)
  (top : ∀ j : Lit, j.1 ∈ L → freq F j ≤ freq F l)

include proj all sat a top

/-- An outside literal j occurring in one removed clause would occur
in all of them. Otherwise a private point with j true could be
modified inside T to satisfy the entire formula. Saturation would
then put j in every clause with the opposite pivot too, contradicting
maximal frequency. -/
theorem isolated {C j} (c : C ∈ F) (p : C l) (q : C j) (b : j.1 ∈ L) (out : j.1 ∉ T) :
    j.1 = l.1 := by
  apply byContradiction
  intro ne
  let H := F.filter fun D => decide (Touch T D)
  have m : C ∈ H := List.mem_filter.mpr ⟨c,decide_eq_true (all _ c p)⟩
  obtain ⟨w,good⟩ : ∃ w, Models w ((H.erase C).map (part T)) := by
    apply byContradiction
    intro no
    have le := proj.minimal ((H.erase C).map (part T)) (List.map_subset _ List.erase_subset)
      ⟨proj.valid,fun v _ f => no ⟨v,f⟩⟩
    change (H.map (part T)).length ≤ _ at le
    rw [List.length_map,List.length_map,List.length_erase_of_mem m] at le
    have := List.length_pos_of_mem m
    omega
  have shared (D) (d : D ∈ F) (t : D l) : D j := by
    apply byContradiction
    intro miss
    obtain ⟨v,y,x,_,r⟩ := Cover.witness s sat b d miss
    apply s.cover (join T v w) (valid s (List.Subset.trans z.sub List.erase_subset) y)
    intro E e
    by_cases h : Touch T E
    · by_cases eq : E = C
      · subst E; exact ⟨j,q,by simp [join,out,x]⟩
      exact inside (good _ (List.mem_map_of_mem ((List.mem_erase_of_ne eq).mpr
        (List.mem_filter.mpr ⟨e,decide_eq_true h⟩))))
    exact outside h (r _ e (by rintro rfl; exact h (all _ d t)))
  have ge := s.shared_degree sat a b (Ne.symm ne) shared
  rw [degree_eq F l] at ge
  have := occurs_iff.mp (s.occurs (l := flip l) a)
  have := top j b
  omega

theorem retained (i) (b : i ∈ K) : degree (dropLit F l) i = degree F i := by
  have ne : i ≠ l.1 := by rintro rfl; exact s.nd.not_mem_erase (z.small b)
  have e (u) : freq (dropLit F l) (i,u) = freq F (i,u) := by
    apply Nat.le_antisymm freq_drop
    apply (s.nodup.sublist List.filter_sublist).length_le_of_subset
    intro C c
    obtain ⟨m,p⟩ := List.mem_filter.mp c
    exact List.mem_filter.mpr ⟨in_drop.mpr ⟨m,fun h => ne (isolated s sat a z proj all top m h
      (of_decide_eq_true p) (List.mem_of_mem_erase (z.small b)) (z.sep _ b))⟩,p⟩
  unfold degree
  rw [e,e]

theorem other (eq : freq F l = T.length+2) :
    Prove F (add l A) (2*T.length-1) := by
  let H := F.filter fun C => decide (C l)
  have sub : H ⊆ dropLit F (flip l) := by
    intro C c
    obtain ⟨d,p⟩ := List.mem_filter.mp c
    exact in_drop.mpr ⟨d,(s.live _ d).opposite (of_decide_eq_true p)⟩
  have t := s.toProblem.unset a
  have state : State H (add l A) := by
    refine ⟨t.valid,fun v q m => proj.cover v (by simp [Sat,empty]) ?_⟩
    intro D d
    obtain ⟨C,c,h,rfl⟩ := src d
    have p := z.hit C c h
    obtain ⟨j,u,x⟩ := m _ (List.mem_filter.mpr ⟨c,decide_eq_true p⟩)
    have b := (s.scope C c _ u).resolve_left (fun y => q ⟨_,Or.inr y,x⟩)
    refine ⟨j,⟨u,byContradiction fun n => ?_⟩,x⟩
    have e := isolated s sat a z proj all top c p u b n
    have same := byContradiction (p := j = l) fun ne =>
      ne_of_flip ne (by rintro rfl; exact (s.live C c).opposite p u) e
    exact q ⟨j,Or.inl same,x⟩
  have minimal := sat (flip l) a
  rw [flip_flip] at minimal
  have dom : Core H (add l A) T := by
    refine ⟨⟨state,z.nd,fun i b => t.free _ (z.sub b),?_⟩,?_,?_⟩
    · intro C c j u
      obtain ⟨m,p⟩ := List.mem_filter.mp c
      by_cases n : j.1 ∈ T
      · exact Or.inr n
      rcases s.scope _ m _ u with h | b
      · exact Or.inl (Or.inr h)
      have e := isolated s sat a z proj all top m (of_decide_eq_true p) u b n
      exact Or.inl (Or.inl (byContradiction fun ne => ne_of_flip ne
        (by rintro rfl; exact (s.live C m).opposite (of_decide_eq_true p) u) e))
    · intro G g r
      exact Nat.le_trans ((s.nodup.sublist List.filter_sublist).length_le_of_subset sub)
        (minimal G (List.Subset.trans g sub) r)
    · intro i b
      obtain ⟨C,c,u,p⟩ := s.active _ (List.mem_of_mem_erase (z.sub b))
      exact ⟨C,List.mem_filter.mpr ⟨c,decide_eq_true (z.hit _ c ⟨_,p,b⟩)⟩,u,p⟩
  exact in_larger (dom.two eq) List.filter_sublist.subset

end Side
end Expansion

namespace Core
variable {F A L} {l : Lit} (s : Core F A L) (sat : Saturated F A L)
  (no : ¬ HasUnit F A) (high : ∀ i ∈ L, 4 ≤ degree F i)
include s

omit s in
theorem some_max (a : l.1 ∈ L) :
    ∃ k : Lit, k.1 ∈ L ∧ ∀ j : Lit, j.1 ∈ L → freq F j ≤ freq F k := by
  obtain ⟨_,⟨k,b,rfl⟩,t⟩ := exists_max_nat (P := fun i => ∃ j : Lit, j.1 ∈ L ∧ freq F j = i)
    (m := F.length) ⟨_,l,a,rfl⟩ (by rintro _ ⟨j,_,rfl⟩; have := freq_add F j; omega)
  exact ⟨k,b,fun j c => t _ ⟨_,c,rfl⟩⟩

include no

theorem neighbor {C} (c : C ∈ F) (p : C l) : ∃ j : Lit, j.1 ∈ L ∧ C j ∧ j.1 ≠ l.1 := by
  apply byContradiction
  intro bad
  apply no
  refine ⟨C,c,s.live C c,l,?_⟩
  intro j q
  by_cases e : j = l
  · exact Or.inl e
  have d := ne_of_flip e (by rintro rfl; exact (s.live C c).opposite p q)
  exact Or.inr ((s.scope C c j q).resolve_right (fun b => bad ⟨_,b,q,d⟩))

include sat

theorem max_opposite (a : l.1 ∈ L) (top : ∀ j : Lit, j.1 ∈ L → freq F j ≤ freq F l) :
    2 ≤ freq F (flip l) := by
  apply Nat.le_of_not_gt
  intro few
  obtain ⟨C,c,p⟩ := s.occurs (l := flip l) a
  obtain ⟨j,b,q,ne⟩ := s.neighbor no c p
  have ge := s.shared_degree (l := flip l) sat a b (Ne.symm ne) (fun D d t =>
    (eq_of_once (by omega) c d p t) ▸ q)
  rw [degree_eq F (flip l),flip_flip] at ge
  have := top j b
  have := occurs_iff.mp (s.occurs (l := flip l) a)
  omega

include high

/-- At deficiency two a minimum degree of four forces each sign
to occur exactly twice, unless there is a unit. -/
theorem balanced_two (len : F.length = L.length+2) (a : l.1 ∈ L) :
    freq F l ≤ 2 := by
  obtain ⟨k,b,top⟩ := some_max (F := F) a
  have := top l a
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨K,T,z⟩ := Expansion.side s sat b
  have := z.sum
  have := z.core.tarsi
  have := freq_add F k
  have pos : 0 < T.length := by omega
  obtain ⟨le,t⟩ := z.count s high pos
  obtain ⟨proj,all⟩ := t (by omega)
  have kp : 0 < K.length := by
    obtain ⟨C,c⟩ := List.exists_mem_of_length_pos z.core.toState.pos
    exact byContradiction fun n => no ⟨C,drop_sub c,s.live C (drop_sub c),flip k,
      fun i p => (z.core.scope C c i p).resolve_right (fun m => n (List.length_pos_of_mem m))⟩
  obtain ⟨i,m,d⟩ := z.core.one_low kp (by omega)
  rw [z.retained s sat b proj all top i m] at d
  have := high i (List.mem_of_mem_erase (z.small m))
  omega

/-- At deficiency three a split on the most frequent literal
suffices unless every sign occurs twice. -/
theorem unbalanced_three (len : F.length = L.length+3)
    (a : l.1 ∈ L) (big : 3 ≤ freq F l) : Prove F A (3*L.length-3) := by
  obtain ⟨k,b,top⟩ := some_max (F := F) a
  have := top l a
  have opp := s.max_opposite sat no b top
  have twoVars : 2 ≤ L.length := by
    obtain ⟨C,c,p⟩ := s.occurs b
    exact Nat.le_trans (s.width no c) (List.length_filter_le ..)
  obtain ⟨K,T,z⟩ := Expansion.side s sat b
  have := z.sum
  have := z.core.tarsi
  have := freq_add F k
  have ge : T.length+2 ≤ freq F k := by
    by_cases pos : 0 < T.length
    · exact (z.count s high pos).1
    omega
  by_cases eq : T.length+2 = freq F k
  · have pos : 0 < T.length := by omega
    obtain ⟨proj,all⟩ := (z.count s high pos).2 (by omega)
    exact split (z.other s sat b proj all top eq.symm)
      (in_larger (z.core.two (by omega)) drop_sub) (by omega)
  obtain ⟨U,V,g⟩ := Expansion.side s sat (l := flip k) b
  have := g.sum
  have := g.core.tarsi
  have := freq_add F (flip k)
  have le : V.length+2 ≤ freq F (flip k) := by
    by_cases pos : 0 < V.length
    · exact (g.count s high pos).1
    omega
  have two : Prove F (add k A) (2*U.length-1) := by
    have p : Prove (dropLit F (flip k)) (add (flip (flip k)) A) (2*U.length-1) := by
      by_cases last : (dropLit F (flip k)).length = U.length+1
      · exact (g.core.one last).mono (by omega)
      exact g.core.two (by omega)
    rw [flip_flip] at p
    exact in_larger p drop_sub
  exact split two (in_larger (z.core.one (by omega)) drop_sub) (by omega)

end Core
end Beavers.Small
