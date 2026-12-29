import Beavers.Degree

/-! Seven clauses always admit a nine-step refutation. -/
namespace Beavers.Small
open Classical

/-- Two units after splitting a four-clause branch. At least one of
them is a unit even without the previous, singular split. -/
private theorem old_unit {F G A l j} (sub : G ⊆ F) (s : State G (add (flip l) A))
    (thin : ¬ Repeated F (flip l)) (u : ¬ HasUnit G (add (flip l) A))
    (len : G.length ≤ 4) (f : Free (add (flip l) A) j) (r : Repeated G j) :
    HasUnit (dropLit F j) (add (flip j) A) := by
  have b := s.branch f
  have := r.drop
  obtain ⟨C,c,D,d,ne,p,q⟩ := pair_short b (no_unit_child u b) (by omega)
  have one {E} (e : E ∈ dropLit G j) (v : Live (add (flip j) (add (flip l) A)) E)
      (sh : Short (add (flip j) (add (flip l) A)) E) (no : ¬ E (flip l)) :
      HasUnit (dropLit F j) (add (flip j) A) := by
    obtain ⟨v,a,b⟩ := v
    obtain ⟨i,t⟩ := sh
    obtain ⟨g,n⟩ := in_drop.mp e
    refine ⟨E,in_drop.mpr ⟨sub g,n⟩,⟨v,?_,b⟩,i,?_⟩
    · rintro ⟨k,p,h⟩
      exact a ⟨k,p.imp_right Or.inr,h⟩
    · intro k p
      exact (t k p).imp_right (fun z => z.imp_right
        (fun m => m.resolve_left (by rintro rfl; contradiction)))
  by_cases h : C (flip l)
  · exact one d q.1 q.2 (fun t => thin ⟨C,sub (drop_sub c),D,sub (drop_sub d),ne,h,t⟩)
  · exact one c p.1 p.2 h

private theorem seven_sparse {F A H l} (s : State F A) (sub : F ⊆ H) (len : F.length ≤ 7)
    (unit : ¬ HasUnit F A) (f : Free A l) (hit : Occurs F l) (thin : ¬ Repeated F (flip l)) :
    Prove H A 9 := by
  obtain ⟨C,c,p⟩ := hit
  have b := s.branch f
  have lt := drop_one c p
  by_cases ex : Occurs F (flip l)
  · obtain ⟨D,d,q⟩ := ex
    by_cases cheap : F.length ≤ (dropLit F l).length+2
    · exact cheap_elim (t := 2) (m := 6) s sub f d q thin cheap len
    by_cases sh : HasUnit (dropLit F l) (add (flip l) A)
    · obtain ⟨j,jf,z,lz,old,_⟩ := follow drop_sub unit f b thin sh
      have inc : dropLit (dropLit F l) j ⊆ F := List.Subset.trans drop_sub drop_sub
      have js := List.Subset.trans inc sub
      by_cases existsOpp : Occurs F (flip j)
      · obtain ⟨X,x,a⟩ := existsOpp
        have := drop_one x a
        exact split (unit_cap (m := 5) (s.other jf) (List.Subset.trans drop_sub sub) old (by omega))
          (small z js (by omega)) (by change 6 + _ + 1 ≤ 9; omega)
      · have u := forget z jf (fun X x a => existsOpp ⟨X,inc x,a⟩)
        exact (small u js (by omega)).mono (by omega)
    · obtain ⟨k,kf,x,y⟩ := balanced b (by omega) sh
      have branch {j} (g : Free (add (flip l) A) j) (r : Repeated (dropLit F l) j) :
          Prove H (add (flip j) A) 4 := by
        have jf : Free A j := ⟨fun h => g.1 (Or.inr h),fun h => g.2 (Or.inr h)⟩
        have u := old_unit drop_sub b thin sh (by omega) g r
        have := (r.mono drop_sub).drop
        exact unit_cap (m := 4) (s.branch jf) (List.Subset.trans drop_sub sub) u (by omega)
      have a := branch (free_flip kf) y
      rw [flip_flip] at a
      exact split a (branch kf x) (by decide)
  · have u := forget b f (fun D d q => ex ⟨D,drop_sub d,q⟩)
    exact (by_clauses 6 u (List.Subset.trans drop_sub sub) (by omega)).mono (by decide)

theorem seven {F A H} (s : State F A) (sub : F ⊆ H) (len : F.length ≤ 7) :
    Prove H A 9 := by
  obtain ⟨G,g,le,z,live⟩ := s.prune
  have gh := List.Subset.trans g sub
  by_cases unit : HasUnit G A
  · exact (unit_cap (m := 6) z gh unit (by omega)).mono (by decide)
  apply byContradiction
  intro hard
  have both (l) (f : Free A l) (hit : Occurs G l) : Repeated G (flip l) :=
    byContradiction fun h => hard (seven_sparse z gh (by omega) unit f hit h)
  have twice (l) (f : Free A l) (hit : Occurs G l) : freq G l = 2 := by
    have q := both l f hit
    have p := both _ (free_flip f) (occurs_iff.mpr (by have := q.two; omega))
    rw [flip_flip] at p
    have lo := p.two
    by_cases hi : freq G l ≥ 3
    · have := freq_add G l
      have := q.drop
      exact False.elim (hard (split
        (by_clauses 5 (z.other f) (List.Subset.trans drop_sub gh) (by omega))
        (by_clauses 4 (z.branch f) (List.Subset.trans drop_sub gh) (by omega)) (by decide)))
    omega
  have reg : Regular G A := by
    intro l f hit
    have := (both l f hit).two
    exact ⟨twice l f hit,twice _ (free_flip f) (occurs_iff.mpr (by omega))⟩
  have branch (l) (f : Free A l) (hit : Occurs G l) : Prove H (add (flip l) A) 4 := by
    obtain ⟨j,jf,a,b,_⟩ := reg.child unit live f hit
    have := freq_add G l
    have := (reg l f hit).1
    exact five_sparse (z.branch f) (List.Subset.trans drop_sub gh) (by omega) jf a b
  rcases dichotomy z (no_closed z unit) with ⟨C,c,_,_,_,t,_⟩ | ⟨l,f,C,c,D,d,ne,p,q⟩
  · exact unit ⟨C,c,t⟩
  have hit : Occurs G l := ⟨C,c,p⟩
  have := (reg _ f hit).2
  have a := branch _ (free_flip f) (occurs_iff.mpr (by omega))
  rw [flip_flip] at a
  exact hard (split a (branch l f hit) (by decide))

end Beavers.Small
