import Beavers.NineInput
import Beavers.Nine8
import Beavers.Nine9
import Beavers.Prefix

/-! A five-variable nine-clause formula requiring at least 13 ER steps. -/
namespace Beavers.Certificate.Nine

private theorem clean : Prefix.Good inputs := by
  have check : ∀ c ∈ inputs, ∀ i ∈ List.range 5,
      c.testBit (2*i+1) → c.testBit (2*i) = false := by decide
  rintro c m ⟨i,p,q⟩
  exact Bool.noConfusion (q.2.symm.trans (check c m i (List.mem_range.mpr p.1) p.2))

private def initial := 2^samples9.length - 1

private theorem start : Matches 5 db9 samples9.length inputs initial := by
  have test : ∀ c ∈ inputs, c < 1024 ∧ lookup db9 samples9.length c = initial := by decide +kernel
  intro c m
  exact ⟨(test c m).1,by rw [(test c m).2]; simp⟩

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 16000 in
private theorem searched : Prefix.test db9 samples9.length db8 samples8.length
    inputs (Prefix.allMoves inputs) initial 4 := by decide +kernel

theorem lower : 13 ≤ B 5 9 := by
  have bound : initial < 2^samples9.length := by decide
  have s := good9.strong bound start (by decide)
  obtain ⟨W,_,pk,e,_⟩ := s
  have h : Refutes formula (B 5 9) := (B_spec 5 9).1 _ ⟨bounded inputs _,by decide,unsat⟩
  rcases ordinary_or_four h pk (e.symm ▸ gate) with ⟨G,r,t,b,l⟩ | cost
  · have no := Prefix.sound good9 good8 clean (fun _ a => Prefix.all_moves clean a.1)
      bound start searched
    exact Nat.le_of_not_gt fun lt => no ⟨G,r,t,b,by omega⟩
  · omega

end Beavers.Certificate.Nine
