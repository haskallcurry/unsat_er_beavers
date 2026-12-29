import Beavers.HardTwo

/-! Save a step on each branch of the general deficiency bound
when the number of clauses exceeds the number of variables by three. -/
namespace Beavers.Small
open Classical

theorem Core.regular_three {F A L} (s : Core F A L) (sat : Saturated F A L)
    (no : ¬ HasUnit F A) (dim : 4 ≤ L.length) (len : F.length = L.length+3)
    (twice : ∀ l : Lit, l.1 ∈ L → freq F l = 2) : Prove F A (4*L.length-7) := by
  have branch (l : Lit) (a : l.1 ∈ L) : Prove F (add (flip l) A) (2*L.length-4) := by
    have low := twice l a
    have g := s.restrict sat a (by
      intro i m _
      unfold degree
      rw [twice (i,true) m,twice (i,false) m]
      omega)
    obtain ⟨C,c,p⟩ := s.occurs a
    obtain ⟨j,b,q,ne⟩ := s.neighbor no c p
    have m := (List.mem_erase_of_ne ne).mpr b
    have := twice j b
    have := freq_decrease c p q
    have := freq_add F l
    have := List.length_erase_of_mem a
    have cheap := g.two_short (j := j) (by omega) m (by omega)
    exact in_larger (cheap.mono (by omega)) drop_sub
  obtain ⟨i,a⟩ := List.exists_mem_of_length_pos (show 0 < L.length by omega)
  exact ((branch (i,false) a).split (branch (i,true) a)).mono (by omega)

theorem Core.three {F A L} (s : Core F A L) (dim : 4 ≤ L.length)
    (len : F.length = L.length+3) : Prove F A (4*L.length-7) := by
  obtain ⟨G,g,sat,e,w⟩ := s.saturate
  have size := e.trans len
  apply w.prove
  have cheap {H U K} (z : Core H U K) (x : K.length = L.length-1)
      (y : H.length+1 = G.length) : Prove H U (4*L.length-9) := by
    have p := z.linear (k := 2) (by omega) (by omega)
    simp only [Nat.reducePow] at p
    exact p.mono (by omega)
  by_cases unit : HasUnit G A
  · obtain ⟨C,c,_,l,t⟩ := unit
    by_cases closed : Below C A
    · exact Prove.leaf c closed
    have p : C l := byContradiction fun n => closed (fun j u =>
      (t j u).resolve_left (by rintro rfl; contradiction))
    have a : l.1 ∈ L := (g.scope C c _ p).resolve_left fun b =>
      closed (fun j u => (t j u).elim (fun e => e.symm ▸ b) id)
    have := g.unit_once a c t
    have := freq_add G l
    exact split (k := 0) (Prove.leaf c t) (in_larger
      (cheap (g.unit_step a c p t) (List.length_erase_of_mem a) (by omega)) drop_sub) (by omega)
  by_cases high : ∀ i ∈ L, 4 ≤ degree G i
  · by_cases big : ∃ l : Lit, l.1 ∈ L ∧ 3 ≤ freq G l
    · obtain ⟨l,a,t⟩ := big
      exact (g.unbalanced_three sat unit high size a t).mono (by omega)
    have each (l : Lit) (a : l.1 ∈ L) : freq G l = 2 := by
      have u := high _ a
      rw [degree_eq G l] at u
      have v : freq G l < 3 := Nat.lt_of_not_ge (fun t => big ⟨l,a,t⟩)
      have y : freq G (flip l) < 3 := Nat.lt_of_not_ge (fun t => big ⟨flip l,a,t⟩)
      omega
    exact g.regular_three sat unit dim size each
  obtain ⟨i,a,low⟩ : ∃ i ∈ L, degree G i < 4 :=
    byContradiction fun no => high fun i a => Nat.le_of_not_gt fun t => no ⟨i,a,t⟩
  have := occurs_iff.mp (g.occurs (l := (i,true)) a)
  have := occurs_iff.mp (g.occurs (l := (i,false)) a)
  unfold degree at low
  obtain ⟨l,b,one,two⟩ : ∃ l : Lit, l.1 ∈ L ∧ freq G (flip l) = 1 ∧ freq G l ≤ 2 := by
    by_cases x : freq G (i,true) = 1
    · exact ⟨(i,false),a,x,by omega⟩
    exact ⟨(i,true),a,by change freq G (i,false) = 1; omega,by omega⟩
  exact (g.elim_cost (k := 4*L.length-9) b one
    (fun _ z => cheap z (List.length_erase_of_mem b))).mono (by omega)

end Beavers.Small
