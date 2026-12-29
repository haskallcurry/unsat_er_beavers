import Beavers.CoverSixPairs
import Beavers.CoverSixReserve
import Beavers.CoverSound

/-! Every passing query includes a clause of the target formula, unless
the chosen faces already contradict saturation. Together with the leaf
proofs, this verifies the search for six active variables. -/
namespace Beavers.Small.Cover.Six

theorem tables : Tables grid :=
  ⟨by decide,index_ok,fun _ => Nat.lt_of_le_of_lt Nat.and_le_right (by decide),hit_iff,hull_eq⟩

private def spare (T L : List Nat) := (T.filter fun c => decide (c ∉ L)).map slot

private theorem spare_mem {i T L} : i ∈ spare T L ↔ ∃ c ∈ T, c ∉ L ∧ slot c = i := by
  simp [spare,and_assoc]

private theorem spare_le {T L k} (h : Target 6 T) (sub : L ⊆ T) (nd : L.Nodup)
    (len : L.length+k = T.length) : (spare T L).length ≤ k := by
  let R := T.filter fun c => decide (c ∉ L)
  have both : (L ++ R).Nodup := by
    refine List.nodup_append.mpr ⟨nd,h.nd.sublist List.filter_sublist,?_⟩
    rintro a m b n rfl
    exact of_decide_eq_true (List.mem_filter.mp n).2 m
  have t := both.length_le_of_subset (List.append_subset.mpr ⟨sub,List.filter_sublist.subset⟩)
  rw [List.length_append] at t
  unfold spare
  rw [List.length_map]
  change R.length ≤ k
  omega

private theorem seen {c j : Nat} {L : List Nat} (m : c ∈ L) (x : c.testBit j) :
    (L.foldl tally (0,0)).1.testBit j := by
  suffices aux : ∀ (T : List Nat) (p : Nat × Nat), p.1.testBit j ∨ c ∈ T →
      (T.foldl tally p).1.testBit j from aux _ _ (Or.inr m)
  intro T
  induction T with
  | nil => simp
  | cons a T ih =>
    intro p b
    rw [List.foldl_cons]
    apply ih
    simp only [tally,Nat.testBit_or,Bool.or_eq_true]
    rcases b with u | t
    · exact Or.inl (Or.inl u)
    rcases List.mem_cons.mp t with rfl | t
    · exact Or.inl (Or.inr x)
    exact Or.inr t

private theorem twice {c d j : Nat} {L : List Nat} (m : c ∈ L) (n : d ∈ L) (ne : c ≠ d)
    (x : c.testBit j) (y : d.testBit j) : (L.foldl tally (0,0)).2.testBit j := by
  suffices aux : ∀ (T : List Nat) (p : Nat × Nat),
      p.2.testBit j ∨ (p.1.testBit j ∧ (c ∈ T ∨ d ∈ T)) ∨ c ∈ T ∧ d ∈ T →
      (T.foldl tally p).2.testBit j from aux _ _ (Or.inr (Or.inr ⟨m,n⟩))
  intro T
  induction T with
  | nil => simp
  | cons a T ih =>
    intro p b
    rw [List.foldl_cons]
    apply ih
    simp only [tally,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
    simp only [List.mem_cons] at b
    grind

variable {T L : List Nat} (h : Target 6 T) (sub : L ⊆ T)
  {opts : Nat} (active : ∀ c ∈ T, c ∉ L → opts.testBit (slot c))

include h active in
private theorem signs_needed {j} (a : j < 12) :
    (¬ (L.foldl tally (0,0)).2.testBit j → 1 ≤ number (spare T L) (load literals j &&& opts)) ∧
    (¬ (L.foldl tally (0,0)).1.testBit j → 2 ≤ number (spare T L) (load literals j &&& opts)) := by
  obtain ⟨c,m,d,n,ne,x,y⟩ := h.twice j a
  let R := (spare T L).filter (load literals j &&& opts).testBit
  have mem (e) (p : e ∈ T) (t : e.testBit j) (v : e ∉ L) : slot e ∈ R := by
    refine List.mem_filter.mpr ⟨spare_mem.mpr ⟨e,p,v,rfl⟩,?_⟩
    exact (Nat.testBit_and ..).trans (Bool.and_eq_true_iff.mpr
      ⟨(sign (h.valid _ p) a).trans t,active _ p v⟩)
  constructor
  · intro no
    by_cases b : c ∈ L
    · exact List.length_pos_of_mem (mem d n y (fun t => no (twice b t ne x y)))
    exact List.length_pos_of_mem (mem c m x b)
  · intro no
    have dn : slot c ≠ slot d := by
      intro e
      have u := (index_ok (h.valid _ m)).2
      rw [e,(index_ok (h.valid _ n)).2] at u
      exact ne u.symm
    have nd : [slot c,slot d].Nodup := by simp [dn]
    exact nd.length_le_of_subset (show [slot c,slot d] ⊆ R from
      List.cons_subset.mpr ⟨mem c m x (fun p => no (seen p x)),List.cons_subset.mpr
        ⟨mem d n y (fun p => no (seen p y)),List.nil_subset _⟩⟩)

include h sub active in
private theorem demand_ok (tag : Nat) :
    let d := demand (grid.uncovered L) opts (L.foldl tally (0,0)) tag
    d.2 ≤ number (spare T L) d.1 := by
  simp only [demand]
  split
  · rename_i a
    split
    · rename_i z
      obtain ⟨c,m,x⟩ := h.cover tag a
      have u : c ∉ L := fun p => (tables.open_iff h sub a).mp z _ p x
      exact List.length_pos_of_mem (show slot c ∈ (spare T L).filter (load through tag &&& opts).testBit
        from List.mem_filter.mpr ⟨spare_mem.mpr ⟨c,m,u,rfl⟩,(Nat.testBit_and ..).trans
          (Bool.and_eq_true_iff.mpr ⟨in_through (h.valid _ m) a x,active _ m u⟩)⟩)
    exact Nat.zero_le _
  split
  · split
    · exact Nat.zero_le _
    exact (signs_needed h active (j := tag-64) (by omega)).1 (by assumption)
  split
  · split
    · exact Nat.zero_le _
    exact (signs_needed h active (j := tag-76) (by omega)).2 (by assumption)
  exact Nat.zero_le _

include h sub in
private theorem clipped_zero (nd : L.Nodup) (s : Nat) : (clipped L s).2 = 0 := by
  unfold clipped
  split
  · rfl
  rename_i c b
  have m := sub (List.mem_of_getElem? b)
  have v := h.valid c m
  have rest : L.erase c ⊆ T := List.Subset.trans List.erase_subset sub
  have e : hull (face (slot c) &&& remaining (L.erase c)) = c := by
    apply hull_eq v
    · exact Nat.lt_of_le_of_lt Nat.and_le_left (tables.bounded v)
    · intro x a t
      rw [Nat.testBit_and,Bool.and_eq_true] at t
      exact (hit_iff v a).mp t.1
    apply (h.spans _ m).mono
    intro x a t
    rw [Nat.testBit_and,Bool.and_eq_true]
    refine ⟨(hit_iff v a).mpr t.1, (tables.open_iff h rest a).mpr ?_⟩
    intro d p
    have ne : d ≠ c := by
      rintro rfl
      exact nd.not_mem_erase p
    exact t.2 d (rest p) ne
  simp [e]

theorem verified : Verified grid 13 := by
  refine ⟨tables,pair,?_,?_⟩
  · intro T L opts stream k h sub nd len active pass
    change (query L (grid.uncovered L) opts stream k).2 ≠ 0 at pass
    change ∃ c ∈ T, c ∉ L ∧ (query L (grid.uncovered L) opts stream k).1.testBit (slot c)
    simp only [query] at pass ⊢
    split at pass
    · exact False.elim (pass (clipped_zero h sub nd stream))
    rename_i notClipped
    simp only [notClipped]
    have p := request_ok (demand_ok h sub active) pass (spare_le h sub nd len)
    obtain ⟨i,m⟩ := List.exists_mem_of_length_pos p
    obtain ⟨a,t⟩ := List.mem_filter.mp m
    obtain ⟨c,b,u,rfl⟩ := spare_mem.mp a
    exact ⟨c,b,u,t⟩
  · intro B A F L stream sup ok
    change certify L stream ≠ 0 at ok
    change ∀ c ∈ L, Supplied 6 B F A c at sup
    simp only [certify] at ok
    split at ok
    · split at ok
      · exact chain_sound sup (by assumption)
      contradiction
    · split at ok
      · exact testTree_sound sup (by assumption)
      contradiction

end Beavers.Small.Cover.Six
