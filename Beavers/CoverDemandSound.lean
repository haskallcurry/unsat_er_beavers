import Beavers.CoverPairs
import Beavers.CoverReserve

/-! Any successful query includes a clause of the target formula, unless
the chosen faces already contradict saturation. Together with the leaf
proofs, this verifies the search for every checked set of masks. -/
namespace Beavers.Small.Cover.Masks
open Query

variable {g : Masks} (ok : g.Checked)

theorem Checked.tables {db read certify} (a : g.Checked) : Tables (g.grid db read certify) :=
  ⟨a.positive,a.index,a.bounded,a.hit,a.hull⟩

private def spare (g : Masks) (T L : List Nat) := (T.filter fun c => decide (c ∉ L)).map g.slot

private theorem spare_mem {i T L} : i ∈ spare g T L ↔ ∃ c ∈ T, c ∉ L ∧ g.slot c = i := by
  simp [spare,and_assoc]

private theorem spare_le {T L k} (h : Target g.dim T) (sub : L ⊆ T) (nd : L.Nodup)
    (len : L.length+k = T.length) : (spare g T L).length ≤ k := by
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

variable {T L : List Nat} (h : Target g.dim T) (sub : L ⊆ T)
  {opts : Nat} (active : ∀ c ∈ T, c ∉ L → opts.testBit (g.slot c))

include h active ok in
private theorem signs_needed {j} (a : j < g.dim+g.dim) :
    (¬ (L.foldl tally (0,0)).2.testBit j → 1 ≤ number (spare g T L) (g.signs j &&& opts)) ∧
    (¬ (L.foldl tally (0,0)).1.testBit j → 2 ≤ number (spare g T L) (g.signs j &&& opts)) := by
  obtain ⟨c,m,d,n,ne,x,y⟩ := h.twice j a
  let R := (spare g T L).filter (g.signs j &&& opts).testBit
  have mem (e) (p : e ∈ T) (t : e.testBit j) (v : e ∉ L) : g.slot e ∈ R := by
    refine List.mem_filter.mpr ⟨spare_mem.mpr ⟨e,p,v,rfl⟩,?_⟩
    exact (Nat.testBit_and ..).trans (Bool.and_eq_true_iff.mpr
      ⟨(ok.sign (h.valid _ p) a).trans t,active _ p v⟩)
  constructor
  · intro no
    by_cases b : c ∈ L
    · exact List.length_pos_of_mem (mem d n y (fun t => no (twice b t ne x y)))
    exact List.length_pos_of_mem (mem c m x b)
  · intro no
    have dn : g.slot c ≠ g.slot d := by
      intro e
      have u := (ok.index (h.valid _ m)).2
      rw [e,(ok.index (h.valid _ n)).2] at u
      exact ne u.symm
    have nd : [g.slot c,g.slot d].Nodup := by simp [dn]
    exact nd.length_le_of_subset (show [g.slot c,g.slot d] ⊆ R from
      List.cons_subset.mpr ⟨mem c m x (fun p => no (seen p x)),List.cons_subset.mpr
        ⟨mem d n y (fun p => no (seen p y)),List.nil_subset _⟩⟩)

include h sub active ok in
private theorem demand_ok {db read certify} (tab : Tables (g.grid db read certify)) (tag : Nat) :
    let d := g.demand (g.remaining L) opts (L.foldl tally (0,0)) tag
    d.2 ≤ number (spare g T L) d.1 := by
  simp only [demand,lookup_eq]
  split
  · rename_i a
    split
    · rename_i z
      obtain ⟨c,m,x⟩ := h.cover tag a
      have u : c ∉ L := fun p => (tab.open_iff h sub a).mp z _ p x
      exact List.length_pos_of_mem (show g.slot c ∈ (spare g T L).filter (g.through tag &&& opts).testBit
        from List.mem_filter.mpr ⟨spare_mem.mpr ⟨c,m,u,rfl⟩,(Nat.testBit_and ..).trans
          (Bool.and_eq_true_iff.mpr ⟨ok.vertex (h.valid _ m) a x,active _ m u⟩)⟩)
    exact Nat.zero_le _
  split
  · split
    · exact Nat.zero_le _
    exact (signs_needed ok h active (j := tag-2^g.dim) (by omega)).1 (by assumption)
  split
  · split
    · exact Nat.zero_le _
    exact (signs_needed ok h active (j := tag-(2^g.dim+(g.dim+g.dim))) (by omega)).2 (by assumption)
  exact Nat.zero_le _

include h sub ok in
private theorem clipped_zero {db read certify} (tab : Tables (g.grid db read certify))
    (nd : L.Nodup) (i s : Nat) : (g.clipped L i s).2 = 0 := by
  unfold clipped
  split
  · rfl
  rename_i c b
  have m := sub (List.mem_of_getElem? b)
  have v := h.valid c m
  have rest : L.erase c ⊆ T := List.Subset.trans List.erase_subset sub
  have e : g.hull (g.face (g.slot c) &&& g.remaining (L.erase c)) = c := by
    apply ok.hull v
    · exact Nat.lt_of_le_of_lt Nat.and_le_left (ok.bounded v)
    · intro x a t
      rw [Nat.testBit_and,Bool.and_eq_true] at t
      exact (ok.hit v a).mp t.1
    apply (h.spans _ m).mono
    intro x a t
    rw [Nat.testBit_and,Bool.and_eq_true]
    refine ⟨(ok.hit v a).mpr t.1, (tab.open_iff h rest a).mpr ?_⟩
    intro d p
    have ne : d ≠ c := by
      rintro rfl
      exact nd.not_mem_erase p
    exact t.2 d (rest p) ne
  simp [e]


include ok in
theorem verified {db read certify cost}
    (pairs : ∀ i ∈ List.range g.size, db i = g.allowed (g.code i))
    (leaf : ∀ {B A F L stream}, (∀ c ∈ L, Supplied g.dim B F A c) →
      certify L stream ≠ 0 → Prove F A cost) :
    Verified (g.grid db read certify) cost := by
  refine ⟨ok.tables,pair ok pairs,?_,leaf⟩
  intro T L opts stream k h sub nd len active pass
  change (g.query read L (g.remaining L) opts stream k).2 ≠ 0 at pass
  change ∃ c ∈ T, c ∉ L ∧ (g.query read L (g.remaining L) opts stream k).1.testBit (g.slot c)
  have tab : Tables (g.grid db read certify) := ok.tables
  have req := demand_ok ok h sub active tab
  have found {mask} (p : 0 < number (spare g T L) mask) :
      ∃ c ∈ T, c ∉ L ∧ mask.testBit (g.slot c) := by
    obtain ⟨i,m⟩ := List.exists_mem_of_length_pos p
    obtain ⟨a,t⟩ := List.mem_filter.mp m
    obtain ⟨c,b,u,rfl⟩ := spare_mem.mp a
    exact ⟨c,b,u,t⟩
  simp only [query] at pass ⊢
  cases e : read stream with
  | clipped i rest =>
    rw [e] at pass
    exact False.elim (pass (clipped_zero ok h sub tab nd i rest))
  | single tag rest =>
    rw [e] at pass
    simp only at pass ⊢
    split at pass
    · contradiction
    rename_i t
    simp only [t,Bool.false_eq_true,↓reduceIte]
    apply found
    have := req tag
    simp at t
    omega
  | group width a b rest =>
    rw [e] at pass
    exact found (request_ok req pass (spare_le h sub nd len))

end Beavers.Small.Cover.Masks
