import Beavers.CoverTernaryCase

/-! Any saturated, nonsingular five-variable core consisting of ten
ternary clauses has a resolution tree with at most fifteen steps. -/
namespace Beavers.Small.Cover.Ternary
open Five (slot code face load db first hull through index_ok hit_iff in_through hull_eq)

theorem tables : Tables grid :=
  ⟨by decide,index_ok,fun _ => Nat.lt_of_le_of_lt Nat.and_le_right (by decide),hit_iff,hull_eq⟩

private theorem clipped_zero {T L} (h : Target 5 T) (sub : L ⊆ T) (nd : L.Nodup) (s : Nat) : (clipped L s).2 = 0 := by
  unfold clipped
  split
  · rfl
  rename_i c b
  have m := sub (List.mem_of_getElem? b)
  have v := h.valid c m
  have rest : L.erase c ⊆ T := List.Subset.trans List.erase_subset sub
  have e : hull (face (slot c) &&& Five.grid.uncovered (L.erase c)) = c := by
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

theorem verified : Verified grid 15 := by
  refine ⟨tables,Five.verified.pair,?_,?_⟩
  · intro T L opts stream k h sub nd _ active ok
    by_cases q : stream.testBit 5
    · exact False.elim (ok (by
        change (query L (grid.uncovered L) opts stream k).2 = 0
        simpa [query,q] using clipped_zero h sub nd stream))
    let v := stream &&& 31
    have a : v < 32 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have z : (grid.uncovered L).testBit v := by
      apply Decidable.byContradiction
      intro no
      unfold v at no
      exact ok (by change (query L (grid.uncovered L) opts stream k).2 = 0; simp [query,q,no])
    obtain ⟨c,m,p⟩ := h.cover v a
    have u : c ∉ L := fun b => (tables.open_iff h sub a).mp z _ b p
    refine ⟨c,m,u,?_⟩
    change (query L (grid.uncovered L) opts stream k).1.testBit (slot c)
    have mem : opts.testBit (slot c) := active _ m u
    unfold v at z
    simp [query,q,z]
    exact ⟨in_through (h.valid _ m) a p,mem⟩
  · intro B A F L stream sup ok
    change certify L stream ≠ 0 at ok
    unfold certify at ok
    split at ok
    · exact testTree_sound sup (by assumption)
    · contradiction

private def used (c i : Nat) := c.testBit i || c.testBit (5+i)
private def coords (c : Nat) := (List.range 5).filter (used c)

/-- Put the three occupied coordinates last and orient them positively. -/
private def normal (c : Nat) : Change :=
  let p := ((List.range 5).filter fun i => !(used c i)) ++ coords c
  let ix := fun i => p[i]?.getD 0
  ⟨ix,fun i => c.testBit (ix i),false⟩

set_option maxHeartbeats 6000000 in
private theorem normalized : ∀ c ∈ List.range 1024, Valid 5 c → (coords c).length = 3 →
    ternary.testBit (slot c) ∧ (normal c).Good 5 ∧ (normal c).trans 5 c = 896 := by
  decide +kernel

private theorem width {B L} (b : Basis 5 B L) (nd : L.Nodup) (C : Clause) :
    (coords (encode 5 B C)).length = (vars C L).length := by
  let S := coords (encode 5 B C)
  let f := fun i => (B i).1
  have bound {i} (m : i ∈ S) := List.mem_range.mp (List.mem_filter.mp m).1
  have sn : S.Nodup := List.nodup_range.sublist List.filter_sublist
  have tn : (S.map f).Nodup := List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun a z n e => n (b.unique _ (bound a) _ (bound z) e)) sn)
  have vn : (vars C L).Nodup := nd.sublist List.filter_sublist
  have occ (i) (a : i < 5) : i ∈ S ↔ C (f i,true) ∨ C (f i,false) := by
    simp only [S,coords,List.mem_filter,List.mem_range,a,true_and,used,Bool.or_eq_true,
      low_bit a,high_bit a,f]
    cases B i with
    | mk x y => cases y <;> simp [flip,or_comm]
  have p : (S.map f).Perm (vars C L) := by
    apply (List.perm_ext_iff_of_nodup tn vn).mpr
    intro x
    rw [List.mem_map,mem_vars]
    constructor
    · rintro ⟨i,m,rfl⟩
      exact ⟨b.mem _ (bound m),(occ _ (bound m)).mp m⟩
    rintro ⟨m,z⟩
    obtain ⟨i,a,rfl⟩ := b.all x m
    exact ⟨i,(occ _ a).mpr z,rfl⟩
  simpa only [List.length_map] using p.length_eq

private theorem start {L : List Nat} (nd : L.Nodup) (dim : L.length = 5) :
    ∃ B, Basis 5 B L := by
  let B (i : Nat) : Lit := (L[i]?.getD 0,true)
  have read (i : Nat) (p : i < 5) : (B i).1 = L[i]'(dim.symm ▸ p) := by
    simp [B,List.getElem?_eq_getElem (show i < L.length by omega)]
  refine ⟨B,by decide,?_,?_,?_⟩
  · intro i p
    rw [read i p]
    exact List.getElem_mem _
  · intro i p j q e
    rw [read i p,read j q] at e
    exact nd.getElem_inj.mp e
  intro x m
  obtain ⟨i,p,e⟩ := List.getElem_of_mem m
  exact ⟨i,by omega,(read i (by omega)).trans e⟩

private theorem pair {T c d} (t : Target 5 T) (m : c ∈ T) (a : d ∈ T) (n : c ≠ d) :
    (load db (slot c)).testBit (grid.slot d) :=
  verified.pair t m a n

theorem solve {F A L} (h : Input F A L) (dim : L.length = 5) (len : F.length = 10)
    (w : ∀ C ∈ F, (vars C L).length = 3) : Prove F A 15 := by
  have key {B} (b : Basis 5 B L) {C} (c : C ∈ F) :=
    normalized _ (List.mem_range.mpr (h.valid b c).1) (h.valid b c)
      ((width b h.core.nd C).trans (w _ c))
  obtain ⟨B,b⟩ := start h.core.nd dim
  obtain ⟨C,c⟩ := List.exists_mem_of_length_pos (show 0 < F.length by omega)
  obtain ⟨_,good,eq⟩ := key b c
  have s := Change.basis good b
  have t := h.target s
  have m : 896 ∈ F.map (encode 5 ((normal (encode 5 B C)).act B)) :=
    List.mem_map.mpr ⟨C,c,(Change.apply_code good B C).trans eq⟩
  obtain ⟨stream,ok⟩ := checked
  apply verified.exhaustive t (fun j u => h.supplied s u) (by rw [List.length_map,len]; decide)
    (by simpa using m) (by simp) _ ok
  intro d a n
  rw [Nat.testBit_and,Bool.and_eq_true]
  constructor
  · obtain ⟨D,p,rfl⟩ := List.mem_map.mp a
    exact (key s p).1
  have neq : 896 ≠ d := fun e => n (List.mem_singleton.mpr e.symm)
  exact pair t m a neq

end Beavers.Small.Cover.Ternary
