import Beavers.NineUpper
import Beavers.SixNineWide
import Beavers.CoverSixCases
import Beavers.CoverSixSound
import Beavers.CoverSixSymmetry

/-! The six-variable upper bound at nine clauses. The wide case
forces a common variable in a restricted partition. The remaining
41 normalized triples are handled by the checked cover search. -/
namespace Beavers.Small
open Cover.Six

theorem six_nine_thirteen {F A L} (s : Core F A L) (dim : L.length = 6) (len : F.length = 9) :
    Prove F A 13 := by
  obtain ⟨G,g,sat,e,w⟩ := s.saturate
  apply w.prove
  apply Classical.byContradiction
  intro hard
  have b : SixNine.Bad G A L := ⟨g,sat,dim,e.trans len,hard⟩
  obtain ⟨C,c,u⟩ := b.binary
  have h : Cover.Input G A L := ⟨g,sat,b.full,b.unit⟩
  have cert : Cover.Certificate 4 5 13 grid roots :=
    ⟨rfl,verified,representative,roots_info,Cover.Six.checked⟩
  exact hard (h.binary cert (e.trans len) (by decide) dim c u)

/-- A uniform upper bound for nine clauses. Pass to a minimal core
and count only its active variables. -/
theorem nine {F A L H} (state : Problem F A L) (sub : F ⊆ H) (len : F.length ≤ 9) :
    Prove H A 13 := by
  obtain ⟨G,K,w,c,_,_,s⟩ := state.core
  have gh := List.Subset.trans w sub
  by_cases small : G.length ≤ 8
  · exact (eight s.toProblem gh small).mono (by decide)
  by_cases few : K.length ≤ 5
  · obtain ⟨b,u⟩ := s.toProblem.renumber
    have d : Bounded (G.map (renum K)) 5 := fun i m => Nat.lt_of_lt_of_le (b i m) few
    exact s.toProblem.pull gh (five_nine (Problem.start u d) (List.Subset.refl _)
      List.length_range (by rw [List.length_map]; omega))
  apply in_larger _ gh
  have := s.tarsi
  by_cases six : K.length = 6
  · exact six_nine_thirteen s six (by omega)
  by_cases seven : K.length = 7
  · exact (s.two (by omega)).mono (by omega)
  exact (s.one (by omega)).mono (by omega)

end Beavers.Small
