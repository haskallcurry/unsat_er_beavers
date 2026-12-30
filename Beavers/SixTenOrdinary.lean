import Beavers.SixTenChecks
import Beavers.Orbits

/-! Ordinary resolution lower bound via six-step prefixes. -/
namespace Beavers.Certificate.SixTen
open Prefix

def formula := inputs.map (decode 6)
private def reps : Cases := [(536,tail0), (2312,tail1), (85,tail2), (2625,tail3), (1169,tail4), (2153,tail5)]

set_option maxHeartbeats 80000000 in
private theorem complete : Eligible 6 10 formula ∧ ¬ Cheap formula 16 := by
  apply orbits (d := 5) (cases := reps) (perms := symmetries) good10 backed_ok
    (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel)
  intro z h
  simp only [reps,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5

theorem instance_ok : Eligible 6 10 formula := complete.1
theorem ordinary : ¬ Cheap formula 16 := complete.2

end Beavers.Certificate.SixTen
