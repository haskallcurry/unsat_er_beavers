import Beavers.StrategyEncoding
import Beavers.Rename
import Beavers.LiteralBounds

/-! Extract a minimally unsatisfiable core and compact its variables,
preserving local strategies, the width bound and the clause bound. -/
namespace Beavers
open Classical Small

variable {F G : CNF} {L : List Nat} {n k b : Nat} {C : Clause}

private theorem back_index {i} (m : i ∈ L) :
    Rename.back L 0 (L.idxOf i) = i := by
  simp [Rename.back,List.idxOf_lt_length_iff.mpr m,List.getElem_idxOf]

private theorem renum_iff (g : Core F empty L) (c : C ∈ F) {l : Lit} :
    renum L C (L.idxOf l.1,l.2) ↔ C l := by
  constructor
  · rintro ⟨i,m,e,t⟩
    change L.idxOf i = L.idxOf l.1 at e
    have a : l.1 ∈ L := List.idxOf_lt_length_iff.mp (e ▸ List.idxOf_lt_length_iff.mpr m)
    have eq := congrArg (Rename.back L 0) e
    rw [back_index m,back_index a] at eq
    subst i; exact t
  exact fun h => ⟨_,(g.scope _ c l h).resolve_left id,rfl,h⟩

theorem Small.Core.compact (g : Core F empty L) :
    Eligible L.length F.length (F.map (renum L)) := by
  obtain ⟨b,u⟩ := g.toProblem.renumber
  refine ⟨⟨b,u,?_,?_⟩,?_,List.length_map _⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ g.nodup
    intro C D c d ne eq
    apply ne
    funext l
    exact propext (by rw [← renum_iff g c,← renum_iff g d,eq])
  · intro X x
    obtain ⟨C,c,rfl⟩ := List.mem_map.mp x
    have p : ¬ Unsat (F.erase C) := by
      intro h
      have := g.minimal _ List.erase_subset (initial h)
      have := List.length_erase_of_mem c
      have := List.length_pos_of_mem c
      omega
    obtain ⟨v,h⟩ : ∃ v, Models v (F.erase C) :=
      byContradiction fun no => p fun v t => no ⟨v,t⟩
    refine ⟨v ∘ Rename.back L 0,?_⟩
    intro Y y ne
    obtain ⟨D,d,rfl⟩ := List.mem_map.mp y
    obtain ⟨l,m,e⟩ := h D ((List.mem_erase_of_ne (by rintro rfl; contradiction : D ≠ C)).mpr d)
    have a := (g.scope _ d _ m).resolve_left id
    exact ⟨_,(renum_iff g d).mpr m,by simp [Function.comp,back_index a,e]⟩
  intro i h
  have a := List.getElem_mem (l := L) h
  obtain ⟨D,d,q,t⟩ := g.active _ a
  exact ⟨_,List.mem_map_of_mem d,q,_,a,g.nd.idxOf_getElem i h,t⟩

private theorem renum_width (g : Core F empty L) (c : C ∈ F) (f : Bounded F n) :
    literalWidth L.length (renum L C) ≤ literalWidth n C := by
  obtain ⟨A,nd,_,e,l⟩ := literalWidth_list (n := L.length) (C := renum L C)
    (fun j m => g.compact.bound _ ⟨_,List.mem_map_of_mem c,j.2,m⟩)
  obtain ⟨T,_,_,h,t⟩ := literalWidth_list (n := n) (C := C) (fun j m => f _ ⟨_,c,j.2,m⟩)
  let r := fun j : Lit => (L.idxOf j.1,j.2)
  have sub : A ⊆ T.map r := by
    intro j m
    have z : renum L C j := by rw [e]; exact m
    obtain ⟨i,a,u,v⟩ := z
    exact List.mem_map.mpr ⟨(i,j.2),by rw [h] at v; exact v,by simp [r,u]⟩
  rw [← l,← t,← List.length_map (as := T) r]
  exact nd.length_le_of_subset sub

private noncomputable def compactStrategy (s : LocalStrategy F k) (sub : G ⊆ F) (g : Core G empty L) :
    LocalStrategy (G.map (renum L)) k := by
  let f := Rename.back L 0
  apply s.encode (fun i => [f i]) (fun v => v ∘ f) (d := 1) (fun _ => Nat.le_refl _)
    (by simp) (fun i _ _ h => h _ List.mem_cons_self)
  intro S v h C m u
  obtain ⟨D,d,rfl⟩ := List.mem_map.mp m
  have a (l : Lit) (p : D l) : l.1 ∈ L := (g.scope _ d l p).resolve_left id
  have inc (l) (p : D l) : l.1 ∈ S.flatMap (fun i => [f i]) := by
    have j := u _ ((renum_iff g d).mpr p)
    exact List.mem_flatMap.mpr ⟨_,j,by simp [f,back_index (a l p)]⟩
  obtain ⟨l,p,e⟩ := s.safe h D (sub d) inc
  exact ⟨_,(renum_iff g d).mpr p,by simp [Function.comp,f,back_index (a l p),e]⟩

theorem LocalStrategy.core (s : LocalStrategy F k) (u : Unsat F) (f : Bounded F n)
    (narrow : ∀ C ∈ F, literalWidth n C ≤ b) :
    ∃ n' m G, n' ≤ n ∧ m ≤ F.length ∧ Eligible n' m G ∧
      (∀ C ∈ G, literalWidth n' C ≤ b) ∧ Nonempty (LocalStrategy G k) := by
  obtain ⟨G,L,h,a,_,l,g⟩ := (Problem.start u f).core
  rw [List.length_range] at l
  refine ⟨_,_,_,l,a,g.compact,?_,⟨compactStrategy s h g⟩⟩
  intro C m
  obtain ⟨D,d,rfl⟩ := List.mem_map.mp m
  exact Nat.le_trans (renum_width g d (fun i ⟨X,x,p,t⟩ => f _ ⟨X,h x,p,t⟩)) (narrow D (h d))

end Beavers
