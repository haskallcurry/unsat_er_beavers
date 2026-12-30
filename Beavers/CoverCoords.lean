import Beavers.CoverChange

/-! Count occupied coordinates in a signed basis and put the occupied
coordinates last. A finite check in each dimension verifies the
particular image used to start the search. -/
namespace Beavers.Small.Cover

def used (n c i : Nat) := c.testBit i || c.testBit (n+i)
def coords (n c : Nat) := (List.range n).filter (used n c)

/-- Put the occupied coordinates last and orient them positively. -/
def normal (n c : Nat) : Change :=
  let p := ((List.range n).filter fun i => !(used n c i)) ++ coords n c
  let ix := fun i => p[i]?.getD 0
  ⟨ix,fun i => c.testBit (ix i),false⟩

theorem width {n B L} (b : Basis n B L) (nd : L.Nodup) (C : Clause) :
    (coords n (encode n B C)).length = (vars C L).length := by
  let S := coords n (encode n B C)
  let f := fun i => (B i).1
  have bound {i} (m : i ∈ S) := List.mem_range.mp (List.mem_filter.mp m).1
  have sn : S.Nodup := List.nodup_range.sublist List.filter_sublist
  have tn : (S.map f).Nodup := List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun a z n e => n (b.unique _ (bound a) _ (bound z) e)) sn)
  have vn : (vars C L).Nodup := nd.sublist List.filter_sublist
  have occ (i) (a : i < n) : i ∈ S ↔ C (f i,true) ∨ C (f i,false) := by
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

theorem start {n} {L : List Nat} (pos : 0 < n) (nd : L.Nodup) (dim : L.length = n) :
    ∃ B, Basis n B L := by
  let B (i : Nat) : Lit := (L[i]?.getD 0,true)
  have read (i : Nat) (p : i < n) : (B i).1 = L[i]'(dim.symm ▸ p) := by
    simp [B,List.getElem?_eq_getElem (show i < L.length by omega)]
  refine ⟨B,pos,?_,?_,?_⟩
  · intro i p
    rw [read i p]
    exact List.getElem_mem _
  · intro i p j q e
    rw [read i p,read j q] at e
    exact nd.getElem_inj.mp e
  intro x m
  obtain ⟨i,p,e⟩ := List.getElem_of_mem m
  exact ⟨i,by omega,(read i (by omega)).trans e⟩

end Beavers.Small.Cover
