import Beavers.SevenTenOrdinary

/-! No signed ER improvement is possible at cost at most 14. -/
namespace Beavers.Certificate.SevenTen

theorem lower : 15 ≤ B 7 10 :=
  Prefix.of_ordinary instance_ok ordinary (Or.inr ⟨by decide,by decide⟩)

end Beavers.Certificate.SevenTen
