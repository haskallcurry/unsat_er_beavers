import Beavers.FiveTenSteps
import Beavers.PrefixSymmetry

/-! The 36 first resolutions of this example fall in four orbits.
Search four more steps after the representative of each orbit.
When a ten-point packing fails, use progressively smaller packings. -/
namespace Beavers.Certificate.FiveTen
open Prefix

def formula := inputs.map (decode 5)

private theorem data_ok : Input 5 inputs := by decide +kernel
private theorem small : ∀ c ∈ inputs, c < 2^(2*5) := by decide

private theorem clean : Good 5 inputs := by
  rintro c m ⟨i,p,q⟩
  exact Bool.noConfusion (q.2.symm.trans (data_ok.1 c m i (List.mem_range.mpr p.1) p.2))

private def full := 2^samples10.length - 1
private theorem accepts : ∀ c ∈ inputs, lookup db10 samples10.length c = full := by decide +kernel

theorem strong : Strong formula 10 := by
  have inv : Matches 5 db10 samples10.length inputs full := by
    intro c m
    exact ⟨small c m,by rw [accepts c m]; simp⟩
  exact good10.strong (by decide : full < 2^samples10.length) inv (by decide)

theorem instance_ok : Eligible 5 10 formula :=
  Certificate.eligible strong rfl (covers data_ok) data_ok.2.1

private theorem searched {x moves} (b : x < 2^(2*5)) (checked : check x moves)
    (g : Good 5 (x :: inputs)) (t : Ready 5 (x :: inputs) (newMoves 5 x inputs moves) 13) :
    ¬ Cheap ((x :: inputs).map (decode 5)) 14 := by
  let mask := lookup db10 samples10.length x
  have lt : mask < 2^samples10.length := Nat.mod_lt _ (Nat.two_pow_pos _)
  have inv : Matches 5 db10 samples10.length (x :: inputs) mask := by
    intro c m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨b,fun _ e => e⟩
    refine ⟨small c m,?_⟩
    rw [accepts c m]
    intro i p
    have le : i < samples10.length := by
      apply Nat.lt_of_not_ge
      intro this
      have z := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide : 0 < 2) this))
      simp [p] at z
    simp [full,Nat.testBit_two_pow_sub_one,le]
  exact soundWith (d := 4) good10 backed_ok g t lt inv checked

set_option maxHeartbeats 80000000 in
theorem ordinary : ¬ Cheap formula 15 := by
  intro cheap
  obtain ⟨r,a⟩ := first (k := 14) (N := 5) (L := inputs) (cannot strong) (by decide) cheap
  have start : Ready 5 inputs (allMoves 5 inputs) 14 := fun _ h => all_moves clean h.1
  have t₁ : Ready 5 inputs (644 :: tail1) 14 :=
    advance (perms := symmetries) small clean start (by decide) (by decide +kernel)
      (by decide) (searched (by decide) check0)
  have t₂ : Ready 5 inputs (552 :: tail2) 14 :=
    advance (perms := symmetries) small clean t₁ (by decide) (by decide +kernel)
      (by decide) (searched (by decide) check1)
  have t₃ : Ready 5 inputs (550 :: tail3) 14 :=
    advance (perms := symmetries) small clean t₂ (by decide) (by decide +kernel)
      (by decide) (searched (by decide) check2)
  have last : Ready 5 inputs [] 14 :=
    advance (perms := symmetries) small clean t₃ (by decide) (by decide +kernel)
      (by decide) (searched (by decide) check3)
  exact List.not_mem_nil (last r a)

end Beavers.Certificate.FiveTen
