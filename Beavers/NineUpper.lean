import Beavers.NineBinary

/-! The exact five-variable, nine-clause upper bound. Count occurrences
with weight three in binaries and two elsewhere. Every clause contributes
at least six. A binary forces two long companions and hence two extra
contributions of at least two each. -/
namespace Beavers.Small
open Classical FourSeven

theorem width_drop {C L} (nd : L.Nodup) {i} (m : i ∈ vars C L) :
    (vars C (L.erase i)).length + 1 = (vars C L).length := by
  have t := shrink_vars m nd
  have sub : vars C L ⊆ i :: vars C (L.erase i) := by
    intro j b
    by_cases h : j = i
    · simp [h]
    obtain ⟨c,p⟩ := mem_vars.mp b
    exact List.mem_cons_of_mem _ (mem_vars.mpr ⟨(List.mem_erase_of_ne h).mpr c,p⟩)
  have := (nd.sublist List.filter_sublist).length_le_of_subset sub
  change (vars C L).length ≤ (vars C (L.erase i)).length + 1 at this
  omega

theorem width_keep {C L i} (nd : L.Nodup) (n : i ∉ vars C L) : vars C (L.erase i) = vars C L := by
  apply (List.erase_sublist.filter _).eq_of_length_le
  apply (nd.sublist List.filter_sublist).length_le_of_subset
  intro j m
  have ne : j ≠ i := by rintro rfl; contradiction
  exact mem_vars.mpr ⟨(List.mem_erase_of_ne ne).mpr (mem_vars.mp m).1,(mem_vars.mp m).2⟩

namespace Nine

private theorem long_mass {F L} (w : ∀ C ∈ F, 2 ≤ (vars C L).length) {D E}
    (d : D ∈ F) (e : E ∈ F) (ne : D ≠ E)
    (x : 4 ≤ (vars D L).length) (y : 4 ≤ (vars E L).length) :
    6 * F.length + 2 * ((vars D L).length-3) + 2 * ((vars E L).length-3) ≤
      (L.map (mass F L)).sum := by
  have aux (G : CNF) (u : ∀ C ∈ G, 2 ≤ (vars C L).length) :
      6 * G.length + (if D ∈ G then 2*((vars D L).length-3) else 0) +
        (if E ∈ G then 2*((vars E L).length-3) else 0) ≤ (L.map (mass G L)).sum := by
    induction G with
    | nil => simp
    | cons C G ih =>
      have t := ih (fun J j => u J (List.mem_cons_of_mem _ j))
      have r := mass_row C G L L
      have := u C List.mem_cons_self
      rw [List.length_cons]
      unfold charge at r
      by_cases a : D = C
      · subst C
        simp only [List.mem_cons,Ne.symm ne,false_or,true_or,↓reduceIte]
        split at r <;> omega
      by_cases b : E = C
      · subst C
        simp only [List.mem_cons,ne,false_or,true_or,↓reduceIte]
        split at r <;> omega
      simp only [List.mem_cons,a,b,false_or]
      split at r <;> omega
  simpa only [d,e,↓reduceIte] using aux _ w

variable {F A L C l k} (h : Bad F A L) (e : Binary F A L C l k)
include h

theorem Bad.four_mass (i) (a : i ∈ L) (d : Small.degree F i = 4) : mass F L i = 8 := by
  have nil (b : Bool) : freq (binaries F L) (i,b) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨D,c,p⟩ := occurs_iff.mpr pos
    obtain ⟨m,w⟩ := List.mem_filter.mp c
    obtain ⟨_,u⟩ := h.toBinary a m p (of_decide_eq_true w)
    have z := degree_eq F (i,b)
    rw [u.low h,u.high h] at z
    change Small.degree F i = 2+3 at z
    omega
  unfold mass
  rw [nil true,nil false]
  unfold Small.degree at d; omega

theorem Bad.high_pair (i) (a : i ∈ L) (d : Small.degree F i = 6) :
    (freq F (i,true) = 3 ∧ freq F (i,false) = 3) ∨
    ∃ b, ∃ j ∈ L, j ≠ i ∧ Small.degree F j = 4 ∧
      ∀ C ∈ F, C (i,b) ↔ C (j,true) ∨ C (j,false) := by
  have p := h.limit (l := (i,true)) a
  have q := h.limit (l := (i,false)) a
  unfold Small.degree at d
  by_cases x : freq F (i,true) = 4
  · exact Or.inr ⟨true,h.four a x⟩
  by_cases y : freq F (i,false) = 4
  · exact Or.inr ⟨false,h.four a y⟩
  exact Or.inl (by omega)

include e in
theorem Binary.impossible : False := by
  obtain ⟨D,d,_,p,q,w⟩ := e.next h
  obtain ⟨E,z,_,v,_,u⟩ := e.rev.next h
  have ne : D ≠ E := by rintro rfl; exact (h.core.live D d).opposite v q
  have lower := long_mass (fun _ c => h.core.width h.unit c) d z ne w u
  have upper := Eight.sum_bound (L := L) (f := mass F L) (m := 12) (fun i a => (h.charge i a).1)
  rw [h.dim] at upper
  rw [h.len] at lower
  have all (i) (a : i ∈ L) : Small.degree F i ≠ 4 := by
    intro t
    have le := Eight.sum_bound (L := L.erase i) (f := mass F L) (m := 12)
      (fun j m => (h.charge j (List.mem_of_mem_erase m)).1)
    rw [List.length_erase_of_mem a,h.dim] at le
    rw [Eight.sum_erase _ a,h.four_mass i a t] at lower
    omega
  have x := e.charge h
  have y := e.rev.charge h
  have b := (List.mem_erase_of_ne e.ne).mpr e.b
  have le := Eight.sum_bound (L := (L.erase l.1).erase k.1) (f := mass F L) (m := 12)
    (fun j m => (h.charge j (List.mem_of_mem_erase (List.mem_of_mem_erase m))).1)
  rw [List.length_erase_of_mem b,List.length_erase_of_mem e.a,h.dim] at le
  rw [Eight.sum_erase _ e.a,Eight.sum_erase _ b] at lower
  have four : (vars D L).length = 4 := by omega
  have ex : ∃ i ∈ vars D L, i ≠ l.1 ∧ i ≠ k.1 := by
    apply byContradiction
    intro no
    have sub : vars D L ⊆ [l.1,k.1] := by
      intro i m
      simp
      exact byContradiction (fun n => no ⟨i,m,fun t => n (Or.inl t),fun t => n (Or.inr t)⟩)
    have t := (h.core.nd.sublist List.filter_sublist).length_le_of_subset sub
    change (vars D L).length ≤ 2 at t; omega
  obtain ⟨i,m,il,ik⟩ := ex
  have a := (mem_vars.mp m).1
  have r := (List.mem_erase_of_ne ik).mpr ((List.mem_erase_of_ne il).mpr a)
  have lim := Eight.sum_bound (L := ((L.erase l.1).erase k.1).erase i)
    (f := mass F L) (m := 12)
    (fun j t => (h.charge j (List.mem_of_mem_erase (List.mem_of_mem_erase
      (List.mem_of_mem_erase t)))).1)
  rw [List.length_erase_of_mem r,List.length_erase_of_mem b,List.length_erase_of_mem e.a,h.dim] at lim
  rw [Eight.sum_erase _ r] at lower
  have deg := (h.charge i a).2 (by omega)
  rcases h.high_pair i a deg with ⟨j,t⟩ | ⟨_,v,s,_,g,_⟩
  · obtain ⟨f,g⟩ := h.three a j t
    have reg := g.regular l ((List.mem_erase_of_ne (Ne.symm il)).mpr e.a)
    have keep : ¬ D (i,f) := fun h' => by
      have := freq_decrease d h' p
      rw [e.low h] at this; omega
    have := width_drop h.core.nd m
    exact g.not_three (in_drop.mpr ⟨d,keep⟩) (by omega)
  · exact all v s g

theorem Bad.wide (C) (c : C ∈ F) : 3 ≤ (vars C L).length := by
  apply Nat.lt_of_not_ge
  intro small
  have := h.core.width h.unit c
  obtain ⟨i,m⟩ := List.exists_mem_of_length_pos (show 0 < (vars C L).length by omega)
  obtain ⟨a,p⟩ := mem_vars.mp m
  obtain ⟨b,t⟩ : ∃ b, C (i,b) := p.elim (fun q => ⟨true,q⟩) (fun q => ⟨false,q⟩)
  obtain ⟨_,u⟩ := h.toBinary a c t small
  exact Binary.impossible h u

/-- A split with three copies of each sign must leave four binary
clauses on one side. At most three original clauses can shorten. -/
theorem Bad.unbalanced (i) (a : i ∈ L) :
    ¬ (freq F (i,true) = 3 ∧ freq F (i,false) = 3) := by
  rintro ⟨p,q⟩
  obtain ⟨b,g⟩ := h.three a p q
  let G := binaries (dropLit F (i,b)) (L.erase i)
  have sub : G ⊆ F.filter fun C => decide (C (i,!b)) := by
    intro C c
    obtain ⟨m,r⟩ := List.mem_filter.mp c
    obtain ⟨d,n⟩ := in_drop.mp m
    have le := of_decide_eq_true r
    have big := h.wide _ d
    have t : i ∈ vars C L := by
      apply byContradiction
      intro no
      rw [width_keep h.core.nd no] at le
      omega
    refine List.mem_filter.mpr ⟨d,decide_eq_true ?_⟩
    have := (mem_vars.mp t).2
    cases b <;> simp only [Bool.not_false,Bool.not_true] <;> grind
  have le : G.length ≤ freq F (i,!b) :=
    (g.core.nodup.sublist List.filter_sublist).length_le_of_subset sub
  have t : 4 ≤ G.length := g.four_binaries
  cases b <;> simp only [Bool.not_true,Bool.not_false] at le <;> omega

/-- Every variable of degree six must then be paired with a distinct
variable of degree four. This is inconsistent with 27 incidences. -/
theorem Bad.impossible : False := by
  have low := Eight.wide_sum h.wide
  rw [h.len] at low
  have ex : ∃ i ∈ L, Small.degree F i = 6 := by
    apply byContradiction
    intro no
    have le := Eight.sum_bound (L := L) (f := Small.degree F) (m := 5) (by
      intro i a
      have := h.degree i a
      have n : Small.degree F i ≠ 6 := fun e => no ⟨i,a,e⟩
      omega)
    rw [h.dim] at le; omega
  obtain ⟨i,a,di⟩ := ex
  obtain ⟨b,j,m,ne,dj,cover⟩ := (h.high_pair i a di).resolve_left (h.unbalanced i a)
  have t := (List.mem_erase_of_ne ne).mpr m
  have le := Eight.sum_bound (L := (L.erase i).erase j) (f := Small.degree F) (m := 5) (by
    intro k s
    have u := List.mem_of_mem_erase s
    have v := List.mem_of_mem_erase u
    have ki : k ≠ i := by rintro rfl; exact h.core.nd.not_mem_erase u
    have kj : k ≠ j := by rintro rfl; exact (h.core.nd.erase _).not_mem_erase s
    have := h.degree k v
    apply Nat.le_of_not_gt
    intro gt
    obtain ⟨c,r,w,_,dr,cover'⟩ :=
      (h.high_pair k v (by omega)).resolve_left (h.unbalanced k v)
    by_cases eq : r = j
    · subst r
      have e := h.core.distinct (l := (k,c)) (k := (i,b)) h.sat v a
        (fun C d p => (cover C d).mpr ((cover' C d).mp p))
        (fun C d p => (cover' C d).mpr ((cover C d).mp p))
      exact ki (Prod.mk.inj e).1
    have ri : r ≠ i := by rintro rfl; omega
    have z := (List.mem_erase_of_ne eq).mpr ((List.mem_erase_of_ne ri).mpr w)
    have lim := Eight.sum_bound (L := ((L.erase i).erase j).erase r)
      (f := Small.degree F) (m := 6)
      (fun x y => h.degree x (List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase y))))
    rw [List.length_erase_of_mem z,List.length_erase_of_mem t,List.length_erase_of_mem a,h.dim] at lim
    rw [Eight.sum_erase _ a,Eight.sum_erase _ t,Eight.sum_erase _ z] at low
    omega)
  rw [List.length_erase_of_mem t,List.length_erase_of_mem a,h.dim] at le
  rw [Eight.sum_erase _ a,Eight.sum_erase _ t] at low
  omega

end Nine

theorem five_nine_core {F A L} (s : Core F A L) (e : L.length = 5) (m : F.length = 9) :
    Prove F A 13 := by
  obtain ⟨G,g,t,l,w⟩ := s.saturate
  exact w.prove (byContradiction fun h => Nine.Bad.impossible ⟨g,t,e,l.trans m,h⟩)

theorem five_nine : Solves 5 9 13 := by
  intro F A L H s sub e len
  obtain ⟨G,K,g,le,_,dim,z⟩ := s.core
  have gh := List.Subset.trans g sub
  by_cases sm : G.length ≤ 8
  · exact (eight z.toProblem gh sm).mono (by decide)
  by_cases few : K.length ≤ 4
  · obtain ⟨b,u⟩ := z.toProblem.renumber
    have d : Bounded (G.map (renum K)) 4 := fun i m => Nat.lt_of_lt_of_le (b i m) few
    exact (z.toProblem.pull gh (Near.four_of_length d u (by rw [List.length_map]; omega))).mono
      (by decide)
  exact in_larger (five_nine_core z (by omega) (by omega)) gh

end Beavers.Small
