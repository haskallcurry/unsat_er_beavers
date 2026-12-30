import Beavers.SevenTenWide
import Beavers.CoverSevenSymmetry
import Beavers.CoverSevenCases

/-! Ten clauses on seven active variables always admit an ordinary
resolution refutation with at most fifteen steps. -/
namespace Beavers.Small

theorem seven_ten_fifteen : CoreCost 7 10 15 := by
  intro F A L s dim len
  obtain ⟨G,g,sat,e,w⟩ := s.saturate
  apply w.prove
  apply Classical.byContradiction
  intro hard
  have high := g.high_three sat (by omega) (by omega) (r := 13)
    (by rw [dim,e,len]; exact six_nine_thirteen) hard
  have bad : SevenTen.Bad G A L := ⟨high,dim,hard⟩
  obtain ⟨C,c,u⟩ := bad.binary
  have input : Cover.Input G A L := ⟨g,sat,bad.full,high.no⟩
  exact hard (input.binary_of_roots (n := 6) Cover.Seven.representative
    (fun R m => Cover.Seven.handles (Cover.Seven.checked R m))
    (e.trans len) (by decide) dim c u)

end Beavers.Small
