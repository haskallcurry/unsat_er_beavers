import Beavers.Certificate

/-! Skip immediate tautologies when checking a weight table. A pair
of opposite literals survives every further addition of a literal.
The low bit in each consecutive pair is selected by (4^N - 1) / 3. -/
namespace Beavers.Certificate

def live (N c : Nat) := (c &&& (c >>> 1) &&& ((2^(2*N)-1)/3)) == 0

def checkRank (N w : Nat) : Bool :=
  (List.range (2^(2*N))).all fun c =>
    if live N c then
      (List.range N).all fun i =>
        let a := rank w (c ||| 2^(2*i))
        let b := rank w (c ||| 2^(2*i+1))
        let x := rank w c
        decide (a ≤ x) && decide (b ≤ x) && decide (x ≤ a+b)
    else rank w c == 0

def checkWitnesses (N db : Nat) (W : List (List Nat × Nat)) (k : Nat) : Bool :=
  W.all (fun z => decide (z.1.length = k ∧ (∀ x ∈ z.1, valid N x) ∧ k < rank z.2 0) &&
    checkRank N z.2) &&
  (List.range (2^(2*N))).all fun c =>
    lookup db W.length c == 0 || (List.range W.length).all fun j =>
      !(lookup db W.length c).testBit j ||
      let z := W[j]?.getD ([],0)
      safe z.1 c && decide (rank z.2 c ≤ 1)

private theorem closed {N c : Nat} (h : live N c = false) (d : Nat) :
    live N (c ||| d) = false := by
  let f (x : Nat) := x &&& (x >>> 1) &&& ((2^(2*N)-1)/3)
  have e : f c &&& f (c ||| d) = f c := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [f,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_or]
    grind
  have ne : f c ≠ 0 := by simpa [f,live] using h
  suffices f (c ||| d) ≠ 0 by simpa [f,live] using this
  intro z
  rw [z,Nat.and_zero] at e
  exact ne e.symm

theorem checkRank_ok {N w} (t : checkRank N w) : Admissible N w := by
  intro c m i a
  have x := List.all_eq_true.mp t c m
  by_cases h : live N c
  · simp only [h,↓reduceIte] at x
    have e := List.all_eq_true.mp x i a
    simp only [Bool.and_eq_true,decide_eq_true_eq] at e
    exact ⟨e.1.1,e.1.2,e.2⟩
  have hz := closed (Bool.eq_false_iff.mpr h)
  have hi := List.mem_range.mp a
  have z {d} (l : d < 2^(2*N)) (q : live N d = false) : rank w d = 0 := by
    have f := List.all_eq_true.mp t d (List.mem_range.mpr l)
    simpa [q] using f
  have s := z (Nat.or_lt_two_pow (List.mem_range.mp m)
    (Nat.pow_lt_pow_right (by decide) (by omega))) (hz (2^(2*i)))
  have r := z (Nat.or_lt_two_pow (List.mem_range.mp m)
    (Nat.pow_lt_pow_right (by decide) (by omega))) (hz (2^(2*i+1)))
  simp [s,r,z (List.mem_range.mp m) (Bool.eq_false_iff.mpr h)]

theorem checkWitnesses_ok {N db W k} (h : checkWitnesses N db W k) : Trusted N db W k := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro z m
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp a z m)
    obtain ⟨l,v,r⟩ := of_decide_eq_true p
    exact ⟨l,v,r,checkRank_ok q⟩
  · intro c m j u t
    have x := List.all_eq_true.mp b c m
    rcases Bool.or_eq_true_iff.mp x with e | e
    · simp [eq_of_beq e] at t
    · have y := List.all_eq_true.mp e j u
      simpa [t] using y

end Beavers.Certificate
