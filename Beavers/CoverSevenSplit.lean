import Beavers.CoverSplit
import Beavers.CoverSevenSound

/-! Specialize the signed-permutation splits to seven variables.
Every candidate slot may be used. -/
namespace Beavers.Small.Cover.Seven

def plan : Plan := ⟨grid,through,2^grid.size-1,10,15⟩
theorem sound : plan.Sound :=
  ⟨verified,fun h _ p => candidates_hit (index_ok h).1 (fun _ => sign h) p⟩

abbrev Solved := plan.Solved
abbrev Children := plan.Children

theorem Children.append {R xs ys} (a : Children R xs) (b : Children R ys) :
    Children R (xs ++ ys) := Plan.Children.append a b

theorem Solved.only {c R} (h : Solved (c :: R)) : Children R [c] := Plan.Solved.only h

theorem batch_ok {R cs} (streams : List Nat) (small : R.length + 2 ≤ 10)
    (ok : plan.batch R cs streams) : Children R cs := Plan.batch_ok sound streams small ok

theorem split_ok {R cs} (v moves : Nat) (all : Children R cs)
    (ok : plan.checkSplit R cs v moves) : Solved R := Plan.split_ok sound v moves all ok

set_option exponentiation.threshold 4096 in
theorem handles {R} (h : Solved R) : Handles 7 10 15 R := Plan.all_slots sound rfl h

end Beavers.Small.Cover.Seven
