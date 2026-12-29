import Beavers.MaxSplit
import Beavers.BinaryElim

/-! At deficiency two, attaining the cycle upper bound requires
exactly two occurrences of every literal. -/
namespace Beavers.Small
open Classical

variable {F A L} {l j : Lit} {D : Clause}

/-- Resolving does not remove any nonpivot occurrence from
the clauses left after deleting the main clause. -/
theorem elim_keep (F : CNF) (D : Clause) (ne : j.1 ≠ l.1) :
    freq (dropLit F (flip l)) j ≤ freq (eliminate l D F) j := by
  unfold eliminate
  generalize dropLit F (flip l) = X
  induction X with
  | nil => simp [freq]
  | cons C X ih =>
    have u (q : C j) : reduce l D C j := by
      by_cases p : C l
      · exact (reduce_of_mem p _).mpr (Or.inl ⟨q,fun e => ne (congrArg Prod.fst e)⟩)
      simpa [reduce,p] using q
    by_cases p : C j <;> by_cases b : reduce l D C j <;>
      simp [freq,p,b] at ih u ⊢ <;> omega

theorem elim_loss (F : CNF) (D : Clause) (ne : j.1 ≠ l.1) :
    freq F j ≤ freq (eliminate l D F) j + freq F (flip l) := by
  have := elim_keep F D ne
  have := freq_cross F (flip l) j
  omega

namespace HardTwo

structure Hard (F A L) : Prop where
  core : Core F A L
  len : F.length = L.length+2
  hard : ¬ Prove F A (2*L.length-2)

variable (h : Hard F A L)
include h

theorem Hard.no : ¬ HasUnit F A := by
  rintro ⟨C,c,_,k,t⟩
  apply h.hard
  by_cases closed : Below C A
  · exact Prove.leaf c closed
  have p : C k := byContradiction fun n => closed (fun j u =>
    (t j u).resolve_left (by rintro rfl; contradiction))
  have a : k.1 ∈ L := (h.core.scope C c _ p).resolve_left fun b =>
    closed (fun j u => (t j u).elim (fun e => e.symm ▸ b) id)
  have z := h.core.unit_step a c p t
  have := h.core.unit_once a c t
  have := freq_add F k
  have := List.length_pos_of_mem a
  have := List.length_erase_of_mem a
  have := h.len
  have size : (dropLit F k).length = (L.erase k.1).length+2 := by omega
  have pos : 0 < (L.erase k.1).length := by
    obtain ⟨E,e⟩ := List.exists_mem_of_length_pos z.toState.pos
    apply byContradiction
    intro n
    have le := z.minimal [E] (by simp [e]) ⟨z.valid,fun v q m => by
      obtain ⟨r,u,b⟩ := m E List.mem_cons_self
      exact q ⟨r,(z.scope _ e _ u).resolve_right (fun x => n (List.length_pos_of_mem x)),b⟩⟩
    simp at le; omega
  exact split (k := 0) (Prove.leaf c t) (in_larger (z.two size) drop_sub) (by omega)

theorem Hard.dim : 2 ≤ L.length := by
  obtain ⟨C,c⟩ := List.exists_mem_of_length_pos h.core.toState.pos
  exact Nat.le_trans (h.core.width h.no c) (List.length_filter_le ..)

theorem Hard.degree (i) (a : i ∈ L) : 3 ≤ Small.degree F i := by
  have := h.dim
  have := h.len
  have := List.length_erase_of_mem a
  have := occurs_iff.mp (h.core.occurs (l := (i,true)) a)
  have := occurs_iff.mp (h.core.occurs (l := (i,false)) a)
  unfold Small.degree
  apply Nat.le_of_not_gt
  intro low
  have p := h.core.elim_cost (l := (i,true)) (k := 2*(L.erase i).length-1) a
    (by change freq F (i,false) = 1; omega) (by
      intro G g e
      exact g.two (by simp only at *; omega))
  exact h.hard (p.mono (by omega))

theorem Hard.eliminated (a : l.1 ∈ L) (d : D ∈ F) (p : D (flip l))
    (one : freq F (flip l) = 1) (two : freq F l = 2) :
    Hard (eliminate l D F) A (L.erase l.1) := by
  have := h.dim
  have := h.len
  have := freq_add F (flip l)
  have := List.length_erase_of_mem a
  refine ⟨h.core.elim a d p one,by simp only [eliminate,List.length_map]; omega,?_⟩
  exact fun cheap => h.hard ((by_elim d p cheap).mono (by omega))

/-- If a saturated hard instance has a variable of degree three,
eliminate it. In the smaller hard instance every literal occurs at
most twice. Thus a companion of the unique occurrence appears three
times, once with that sign and twice with the opposite. Splitting on
the companion leaves two deficiency-one problems. -/
private theorem impossible (sat : Saturated F A L)
    (a : l.1 ∈ L) (one : freq F (flip l) = 1) (two : freq F l = 2)
    (ih : ∀ {G K}, K.length < L.length → Hard G A K → ∀ j : Lit, j.1 ∈ K → freq G j ≤ 2) :
    False := by
  obtain ⟨C,c,p⟩ := h.core.occurs (l := flip l) a
  obtain ⟨j,b,q,ne⟩ := h.core.neighbor h.no c p
  let G := eliminate l C F
  have g : Hard G A (L.erase l.1) := h.eliminated a c p one two
  have := List.length_erase_of_mem a
  have := h.dim
  have lim : ∀ k : Lit, k.1 ∈ L.erase l.1 → freq G k ≤ 2 := ih (by omega) g
  have all (D) (d : D ∈ F) (t : D (flip l)) : D j :=
    (eq_of_once (by omega) c d p t) ▸ q
  have ge := h.core.shared_degree (l := flip l) sat a b (Ne.symm ne) all
  rw [degree_eq F (flip l),flip_flip] at ge
  have top (k : Lit) (m : k.1 ∈ L) : freq F k ≤ freq F j := by
    by_cases e : k.1 = l.1
    · have eq : k = l ∨ k = flip l := by
        exact byContradiction fun n => ne_of_flip (fun t => n (Or.inl t))
          (fun t => n (Or.inr t)) e
      rcases eq with rfl | rfl <;> omega
    have t : freq F k ≤ freq G k + freq F (flip l) := elim_loss F C e
    have := lim k ((List.mem_erase_of_ne e).mpr m)
    omega
  have b' : j.1 ∈ L.erase l.1 := (List.mem_erase_of_ne ne).mpr b
  have lo : freq F j ≤ freq G j + freq F (flip l) := elim_loss F C ne
  have := lim _ b'
  have := lim (flip j) b'
  have := h.core.max_opposite sat h.no b top
  have same : freq F (flip j) ≤ freq G (flip j) := by
    have f : freq (dropLit F (flip l)) (flip j) = freq F (flip j) := by
      apply Nat.le_antisymm freq_drop
      apply (h.core.nodup.sublist List.filter_sublist).length_le_of_subset
      intro D d
      obtain ⟨m,t⟩ := List.mem_filter.mp d
      exact List.mem_filter.mpr ⟨in_drop.mpr ⟨m,fun u =>
        (h.core.live _ m).opposite (all D m u) (of_decide_eq_true t)⟩,t⟩
    rw [← f]
    exact elim_keep F C ne
  have both : freq F (flip j) = 2 := by omega
  have three : freq F j = 3 := by omega
  have len := h.len
  have sz := List.length_erase_of_mem b
  have y := h.core.restrict (l := flip j) sat b (by intro i m _; have := h.degree i m; omega)
  rw [flip_flip] at y
  have := freq_add F (flip j)
  have cheap := y.one (by change _ = (L.erase j.1).length+1; omega)
  have inc : dropLit G j ⊆ dropLit F j := by
    intro X x
    obtain ⟨m,n⟩ := in_drop.mp x
    obtain ⟨D,d,rfl⟩ := List.mem_map.mp m
    by_cases e : D l
    · exact False.elim (n ((reduce_of_mem e _).mpr (Or.inr ⟨q,fun eq => by have h := congrArg Prod.fst eq; exact ne h⟩)))
    simpa [reduce,e] using (in_drop.mpr (show D ∈ F ∧ ¬ D j from
      ⟨drop_sub d,by simpa [reduce,e] using n⟩))
  obtain ⟨K,_,_,z⟩ := Core.project (h.core.toProblem.set b) (sat j b)
  have sub : (L.erase l.1).erase j.1 ⊆ K := by
    intro i m
    have d := List.mem_of_mem_erase m
    have n : i ≠ j.1 := by rintro rfl; exact (h.core.nd.erase _).not_mem_erase m
    have := g.degree i d
    have := degree_drop g.core.live j i
    obtain ⟨D,t,u,r⟩ := degree_pos.mp (show 0 < Small.degree (dropLit G j) i by omega)
    exact (z.scope _ (inc t) _ r).resolve_left (by
      rintro (eq | v)
      · exact n (congrArg Prod.fst eq)
      exact h.core.free _ (List.mem_of_mem_erase d) _ v)
  have size := ((h.core.nd.erase _).erase _).length_le_of_subset sub
  rw [List.length_erase_of_mem b',List.length_erase_of_mem a] at size
  have := freq_add F j
  have := z.tarsi
  have other := z.one (by omega)
  exact h.hard (split (in_larger cheap drop_sub) (in_larger other drop_sub)
    (by change (L.erase j.1).length + _ + 1 ≤ _; omega))

theorem Hard.bound (j : Lit) (b : j.1 ∈ L) : freq F j ≤ 2 := by
  induction L using (measure (fun K : List Nat => K.length)).wf.induction generalizing F j with
  | h L ih =>
    obtain ⟨G,g,sat,e,w,count⟩ := h.core.saturate_freq
    have hard : Hard G A L := ⟨g,e.trans h.len,fun t => h.hard (w.prove t)⟩
    by_cases high : ∀ i ∈ L, 4 ≤ Small.degree G i
    · exact Nat.le_trans (count j) (g.balanced_two sat hard.no high hard.len b)
    obtain ⟨i,a,low⟩ : ∃ i ∈ L, Small.degree G i < 4 :=
      byContradiction fun no => high fun i a => Nat.le_of_not_gt fun t => no ⟨i,a,t⟩
    have := hard.degree i a
    have := occurs_iff.mp (g.occurs (l := (i,true)) a)
    have := occurs_iff.mp (g.occurs (l := (i,false)) a)
    obtain ⟨l,m,one,two⟩ : ∃ l : Lit, l.1 ∈ L ∧ freq G (flip l) = 1 ∧ freq G l = 2 := by
      unfold Small.degree at *
      by_cases x : freq G (i,true) = 1
      · exact ⟨(i,false),a,x,by omega⟩
      exact ⟨(i,true),a,by change freq G (i,false) = 1; omega,by omega⟩
    exact False.elim (impossible hard sat m one two fun lt g k t => ih _ lt g k t)

/-- If l is singular and its unique clause contains j, add j to all
clauses containing the opposite of l. When j is true we can set l
false, and when j is false the additions have no effect. This puts
j in at least three clauses, contradicting the preceding bound. -/
theorem Hard.regular (a : l.1 ∈ L) : freq F l = 2 := by
  have := h.bound l a
  have := occurs_iff.mp (h.core.occurs (l := l) a)
  by_cases one : freq F l = 1
  · obtain ⟨C,c,p⟩ := h.core.occurs (l := l) a
    obtain ⟨j,b,q,ne⟩ := h.core.neighbor h.no c p
    let f (D : Clause) := if D (flip l) then add j D else D
    let G := F.map f
    have stays (D) : Below D (f D) := by
      intro k t
      unfold f
      split
      · exact Or.inr t
      exact t
    have w : Strengthens F G := by
      intro E e
      obtain ⟨D,d,rfl⟩ := List.mem_map.mp e
      exact ⟨D,d,stays D⟩
    have state : State G A := by
      refine ⟨h.core.valid,?_⟩
      intro v bad m
      have orig {D} (d : D ∈ F) (miss : ¬ D (flip l)) : Sat v D := by
        have r := m _ (List.mem_map_of_mem d)
        simpa [f,miss] using r
      by_cases val : v j.1 = j.2
      · apply h.core.cover (setVar v l.1 (!l.2))
        · rintro ⟨k,u,t⟩
          have n : k.1 ≠ l.1 := by
            intro eq; exact h.core.free _ (eq.symm ▸ a) _ u
          exact bad ⟨_,u,by simpa [setVar,n] using t⟩
        intro D d
        by_cases r : D (flip l)
        · exact ⟨_,r,by simp [setVar,flip]⟩
        by_cases t : D l
        · have u := eq_of_once (by omega) c d p t
          exact ⟨j,u ▸ q,by simp [setVar,ne,val]⟩
        exact sat_set (orig d r) (fun u z => by
          have e : (l.1,u) = l ∨ (l.1,u) = flip l := by
            exact byContradiction fun n => ne_of_flip (fun e => n (Or.inl e))
              (fun e => n (Or.inr e)) rfl
          exact e.elim (fun e => t (e ▸ z)) (fun e => r (e ▸ z)))
      apply h.core.cover v bad
      intro D d
      obtain ⟨k,u,r⟩ := m _ (List.mem_map_of_mem d)
      unfold f at u
      split at u
      · exact ⟨k,u.resolve_left (by rintro rfl; contradiction),r⟩
      exact ⟨k,u,r⟩
    have e : G.length = F.length := List.length_map _
    have core : Core G A L := by
      refine ⟨⟨state,h.core.nd,h.core.free,?_⟩,w.minimal e h.core.minimal,?_⟩
      · intro E m k u
        obtain ⟨D,d,rfl⟩ := List.mem_map.mp m
        unfold f at u
        split at u
        · rcases u with rfl | t
          · exact Or.inr b
          exact h.core.scope _ d _ t
        exact h.core.scope _ d _ u
      intro i m
      obtain ⟨D,d,u,r⟩ := h.core.active i m
      exact ⟨_,List.mem_map_of_mem d,u,stays D _ r⟩
    have lim := Hard.bound ⟨core,e.trans h.len,fun y => h.hard (w.prove y)⟩ j b
    have aux (H : CNF) (sub : H ⊆ F) : Small.degree H l.1 ≤ freq (H.map f) j := by
      rw [degree_eq H l]
      induction H with
      | nil => simp [freq]
      | cons D H ih =>
        obtain ⟨d,y⟩ := List.cons_subset.mp sub
        have t := ih y
        by_cases u : D l
        · have n := (h.core.live D d).opposite u
          have v : f D j := stays D _ ((eq_of_once (by omega) c d p u) ▸ q)
          simp [freq,u,n,v] at t ⊢
          omega
        by_cases r : D (flip l)
        · have v : f D j := by simp [f,r,add]
          simp [freq,u,r,v] at t ⊢
          omega
        by_cases v : f D j <;> simp [freq,u,r,v] at t ⊢ <;> omega
    have le : Small.degree F l.1 ≤ freq G j := aux _ (List.Subset.refl _)
    have := h.degree _ a
    omega
  omega

end HardTwo

/-- Only instances with exactly two occurrences of each sign can
attain the cycle upper bound of 2n−1. -/
theorem Core.two_short (s : Core F A L) (len : F.length = L.length+2)
    (b : j.1 ∈ L) (ne : freq F j ≠ 2) : Prove F A (2*L.length-2) :=
  byContradiction fun no => ne (HardTwo.Hard.regular ⟨s,len,no⟩ b)

end Beavers.Small
