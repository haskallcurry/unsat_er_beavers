import Beavers.FiveTenOrdinary

/-! No signed ER improvement is possible at cost at most 14. -/
namespace Beavers.Certificate.FiveTen

theorem lower : 15 ≤ B 5 10 :=
  Prefix.of_ordinary instance_ok ordinary (Or.inr ⟨by decide,by decide⟩)

end Beavers.Certificate.FiveTen
