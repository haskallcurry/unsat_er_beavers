import Beavers.SixWidth

/-! If a restriction leaves six clauses and fewer than four original
clauses could have shortened to binary clauses, the branch takes at
most six steps. This does not require every variable to survive. -/
namespace Beavers.Small
open Classical FourSeven

theorem Core.wide_six {F A L l} (s : Core F A L) (sat : Saturated F A L)
    (wide : ∀ C ∈ F, 3 ≤ (vars C L).length)
    (a : l.1 ∈ L) (len : (dropLit F l).length = 6) (y : freq F (flip l) ≤ 3) :
    Prove F (add (flip l) A) 6 := by
  obtain ⟨K,_,_,z⟩ := Core.project (s.toProblem.set a) (sat l a)
  by_cases few : K.length ≤ 3
  · obtain ⟨b,u⟩ := z.toProblem.renumber
    have d : Bounded ((dropLit F l).map (renum K)) 3 := fun i m => Nat.lt_of_lt_of_le (b i m) few
    exact z.toProblem.pull drop_sub (Near.one d u (by rw [List.length_map,len]; decide))
  have := z.tarsi
  by_cases five : K.length = 5
  · exact in_larger ((z.one (by omega)).mono (by omega)) drop_sub
  apply byContradiction
  intro hard
  have g : Six.Hard (dropLit F l) (add (flip l) A) K :=
    ⟨z,by omega,len,fun p => hard (in_larger p drop_sub)⟩
  let G := binaries (dropLit F l) K
  have small : G ⊆ F.filter fun C => decide (C (flip l)) := by
    intro C c
    obtain ⟨m,r⟩ := List.mem_filter.mp c
    obtain ⟨d,n⟩ := in_drop.mp m
    refine List.mem_filter.mpr ⟨d,decide_eq_true ?_⟩
    apply byContradiction
    intro no
    have sub : vars C L ⊆ vars C K := by
      intro i u
      obtain ⟨b,t⟩ := mem_vars.mp u
      refine mem_vars.mpr ⟨?_,t⟩
      obtain ⟨v,p⟩ : ∃ v, C (i,v) := t.elim (fun p => ⟨true,p⟩) (fun p => ⟨false,p⟩)
      exact (z.scope C m _ p).resolve_left fun x =>
        x.elim (fun e => no (e ▸ p)) (s.free i b _)
    have upper : (vars C L).length ≤ (vars C K).length := (s.nd.sublist List.filter_sublist).length_le_of_subset sub
    have := of_decide_eq_true r
    have := wide _ d
    omega
  have : G.length ≤ freq F (flip l) :=
    (z.nodup.sublist List.filter_sublist).length_le_of_subset small
  have : 4 ≤ G.length := g.four_binaries
  omega

end Beavers.Small
