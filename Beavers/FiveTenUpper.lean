import Beavers.TenBinary
import Beavers.CoverTernaryProof

/-! The exact upper bound at five variables and ten clauses. -/
namespace Beavers.Small

theorem five_ten_fifteen : CoreCost 5 10 15 := by
  intro F A L s dim len
  obtain ⟨G,g,sat,e,w⟩ := s.saturate
  apply w.prove
  apply Classical.byContradiction
  intro hard
  have b : Ten.Bad G A L := ⟨g,sat,dim,e.trans len,hard⟩
  have h : Cover.Input G A L := ⟨g,sat,b.full,b.unit⟩
  exact hard (Cover.Ternary.solve h dim (e.trans len) (b.ternary b.wide))

end Beavers.Small
