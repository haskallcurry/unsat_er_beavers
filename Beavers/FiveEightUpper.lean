import Beavers.Volume
import Beavers.CoverAnchor
import Beavers.CoverMasks
import Beavers.CoverSymmetry

/-! Ten steps suffice at exactly five active variables and eight
essential clauses. Separate unit and singular reductions, a volume
argument for wide clauses, and the certified binary case. -/
namespace Beavers.Small
open Classical

private theorem wide_eight {F A L} (s : Core F A L) (sat : Saturated F A L) (full : Full F L)
    (dim : L.length = 5) (len : F.length = 8) (wide : ∀ C ∈ F, 3 ≤ (vars C L).length) :
    Prove F A 10 := by
  have bal (l : Lit) (m : l.1 ∈ L) : freq F l ≤ freq F (flip l) := by
    have le := (s.toProblem.set m).volume_le
    rw [List.length_erase_of_mem m,dim] at le
    have := wide_volume (r := 1) s.nd dim m wide
    omega
  have ex : ∃ i ∈ L, 5 ≤ degree F i := by
    apply byContradiction
    intro no
    have upper := Eight.sum_bound (f := degree F) (L := L) (m := 4) (by
      intro i m; exact Nat.le_of_not_gt fun t => no ⟨i,m,t⟩)
    have lower := Eight.wide_sum wide
    rw [dim] at upper
    rw [len] at lower
    omega
  obtain ⟨i,m,t⟩ := ex
  have x := bal (i,true) m
  have y := bal (i,false) m
  change freq F (i,true) ≤ freq F (i,false) at x
  change freq F (i,false) ≤ freq F (i,true) at y
  unfold degree at t
  have short (b : Bool) : Prove F (add (i,!b) A) 4 := by
    have three : 3 ≤ freq F (i,b) := by cases b <;> omega
    have := freq_add F (i,b)
    by_cases four : 4 ≤ freq F (i,b)
    · exact (by_clauses 4 (s.toProblem.step m b).toState drop_sub (by omega)).mono (by decide)
    have z := s.restrict (l := (i,b)) sat m (by
      intro j a _
      have := full (j,true) a
      have := full (j,false) a
      unfold degree; omega)
    have e : (L.erase (i,b).1).length = 4 := by rw [List.length_erase_of_mem m,dim]
    have p := z.one (by omega)
    rw [e] at p
    exact in_larger p drop_sub
  exact ((short false).split (short true)).mono (by decide)

private theorem saturated_eight {F A L} (s : Core F A L) (sat : Saturated F A L)
    (dim : L.length = 5) (len : F.length = 8) : Prove F A 10 := by
  by_cases unit : HasUnit F A
  · obtain ⟨C,c,⟨v,_,x⟩,l,t⟩ := unit
    have le : (vars C L).length ≤ 1 :=
      width_le (R := [l.1]) s.free s.nd (by
        intro i p; rcases t _ p with rfl | u
        · simp
        · exact Or.inr u)
    exact (unit_bound (m := 8) (k := 8) s.toProblem (List.Subset.refl _)
      c v x le (Nat.le_of_eq len) (by rw [dim]; exact four_seven)).mono (by decide)
  by_cases full : Full F L
  · by_cases binary : ∃ C ∈ F, (vars C L).length ≤ 2
    · obtain ⟨C,c,w⟩ := binary
      have input : Cover.Input F A L := ⟨s,sat,full,unit⟩
      have cert : Cover.Certificate 3 4 10 Cover.Five.grid Cover.Five.roots :=
        ⟨rfl,Cover.Five.verified,Cover.Five.representative,Cover.Five.roots_info,Cover.Five.checked⟩
      exact input.binary cert len (by decide) dim c w
    exact wide_eight s sat full dim len (fun C c => Nat.lt_of_not_ge (fun w => binary ⟨C,c,w⟩))
  obtain ⟨l,k,C,c,a,b,_,_,q,one,two,le,bin⟩ := s.singular_pivot sat unit full
  by_cases cheap : freq F (flip l) ≤ 2
  · have z := s.elim_cost (l := flip l) (k := 8) a (by rwa [flip_flip]) (by
      intro G g e
      exact four_seven g.toProblem (List.Subset.refl _)
        (by simp only [flip,List.length_erase_of_mem a,dim]) (by omega))
    exact z.mono (by omega)
  have := degree_eq F l
  have := freq_add F k
  have := freq_add F (flip k)
  by_cases big : 5 ≤ freq F k
  · exact split (by_clauses 6 (s.toProblem.unset b).toState drop_sub (by omega))
      (by_clauses 3 (s.toProblem.set b).toState drop_sub (by omega)) (by decide)
  have u : HasUnit (dropLit F (flip k)) (add k A) := by
    have live := s.live C c
    have f : Free A (flip k) := ⟨s.free _ b _,s.free _ b _⟩
    have v := live.branch f (live.opposite q)
    rw [flip_flip] at v
    exact ⟨C,in_drop.mpr ⟨c,live.opposite q⟩,v,l,bin (by omega)⟩
  exact split (unit_cap (m := 5) (s.toProblem.unset b).toState drop_sub u (by omega))
    (by_clauses 4 (s.toProblem.set b).toState drop_sub (by omega)) (by decide)

theorem five_eight_ten {F A L} (s : Core F A L) (dim : L.length = 5) (len : F.length = 8) :
    Prove F A 10 := by
  obtain ⟨G,g,t,e,w⟩ := s.saturate
  exact w.prove (saturated_eight g t dim (e.trans len))

end Beavers.Small
