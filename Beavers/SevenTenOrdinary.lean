import Beavers.SevenTenSteps
import Beavers.Orbits

/-! Ordinary resolution lower bound via five-step prefixes. -/
namespace Beavers.Certificate.SevenTen
open Prefix

def formula := inputs.map (decode 7)
private def reps : Cases := [(40,tail0), (642,tail1), (9218,tail2), (536,tail3), (4130,tail4), (10756,tail5), (1172,tail6), (4628,tail7), (2180,tail8), (657,tail9), (8528,tail10), (8260,tail11), (10496,tail12), (2150,tail13), (1049,tail14), (5382,tail15)]

set_option maxHeartbeats 80000000 in
private theorem complete : Eligible 7 10 formula ∧ ¬ Cheap formula 15 := by
  apply orbits (d := 4) (cases := reps) (perms := symmetries) good10 backed_ok
    (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel)
  intro z h
  simp only [reps,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15

theorem instance_ok : Eligible 7 10 formula := complete.1
theorem ordinary : ¬ Cheap formula 15 := complete.2

end Beavers.Certificate.SevenTen
