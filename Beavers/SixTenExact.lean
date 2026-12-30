import Beavers.SixTenStructure
import Beavers.CoverSixSymmetry
import Beavers.CoverSixTenCases

/-! Six active variables and ten clauses admit a refutation using
at most sixteen ordinary resolution steps. -/
namespace Beavers.Small

theorem six_ten_sixteen : CoreCost 6 10 16 := by
  intro F A L s dim len
  obtain ⟨G,g,sat,e,w⟩ := s.saturate
  apply w.prove
  apply Classical.byContradiction
  intro hard
  have bad : SixTen.Bad G A L := ⟨g,sat,dim,e.trans len,hard⟩
  have input : Cover.Input G A L := ⟨g,sat,bad.full,bad.unit⟩
  apply hard
  by_cases binary : ∃ C ∈ G, (vars C L).length ≤ 2
  · obtain ⟨C,c,u⟩ := binary
    exact input.binary_of_roots (n := 6) Cover.Six.representative Cover.Six.Ten.checked
      bad.len (by decide) dim c u
  obtain ⟨C,c,u⟩ := bad.short
  exact Cover.Six.Ten.wide Cover.Six.Ten.checked_wide input dim bad.len c u
    (fun D d => Nat.lt_of_not_ge (fun v => binary ⟨D,d,v⟩))

end Beavers.Small
