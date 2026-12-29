import Beavers.FiveTenSteps
import Beavers.Orbits

/-! Ordinary resolution lower bound via five-step prefixes. -/
namespace Beavers.Certificate.FiveTen
open Prefix

def formula := inputs.map (decode 5)
private def reps : Cases := [(650,tail0), (644,tail1), (552,tail2), (550,tail3)]

set_option maxHeartbeats 80000000 in
private theorem complete : Eligible 5 10 formula ∧ ¬ Cheap formula 15 := by
  apply orbits (d := 4) (cases := reps) (perms := symmetries) good10 backed_ok
    (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel)
  intro z h
  simp only [reps,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3

theorem instance_ok : Eligible 5 10 formula := complete.1
theorem ordinary : ¬ Cheap formula 15 := complete.2

end Beavers.Certificate.FiveTen
