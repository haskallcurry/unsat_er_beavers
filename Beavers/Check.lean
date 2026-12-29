import Beavers.Certificate

/-! A faster check for the five-variable weights. Three quarters of
the 1024 codes are tautological. Their weight is zero and adding a
literal cannot give a non-tautological clause. -/
namespace Beavers.Certificate

def live (c : Nat) := (c &&& (c >>> 1) &&& 341) == 0

def checkRank (w : Nat) : Bool :=
  (List.range 1024).all fun c =>
    if live c then
      (List.range 5).all fun i =>
        let a := rank w (c ||| 2^(2*i))
        let b := rank w (c ||| 2^(2*i+1))
        let x := rank w c
        decide (a ≤ x) && decide (b ≤ x) && decide (x ≤ a+b)
    else rank w c == 0

def checkWitnesses (db : Nat) (W : List (List Nat × Nat)) (k : Nat) : Bool :=
  W.all (fun z => decide (z.1.length = k ∧ (∀ x ∈ z.1, valid 5 x) ∧ k < rank z.2 0) &&
    checkRank z.2) &&
  (List.range 1024).all fun c =>
    lookup db W.length c == 0 || (List.range W.length).all fun j =>
      !(lookup db W.length c).testBit j ||
      let z := W[j]?.getD ([],0)
      safe z.1 c && decide (rank z.2 c ≤ 1)

set_option maxHeartbeats 8000000 in
private theorem closed : ∀ c ∈ List.range 1024, live c = false → ∀ i ∈ List.range 5,
    live (c ||| 2^(2*i)) = false ∧ live (c ||| 2^(2*i+1)) = false := by decide +kernel

theorem checkRank_ok {w} (t : checkRank w) : Admissible 5 w := by
  intro c m i a
  have x := List.all_eq_true.mp t c m
  by_cases h : live c
  · simp only [h,↓reduceIte] at x
    have e := List.all_eq_true.mp x i a
    simp only [Bool.and_eq_true,decide_eq_true_eq] at e
    exact ⟨e.1.1,e.1.2,e.2⟩
  have hz := closed c m (Bool.eq_false_iff.mpr h) i a
  have hi := List.mem_range.mp a
  have z {d} (l : d < 2^10) (q : live d = false) : rank w d = 0 := by
    have f := List.all_eq_true.mp t d (List.mem_range.mpr l)
    simpa [q] using f
  have s := z (Nat.or_lt_two_pow (List.mem_range.mp m)
    (Nat.pow_lt_pow_right (by decide) (by omega))) hz.1
  have r := z (Nat.or_lt_two_pow (List.mem_range.mp m)
    (Nat.pow_lt_pow_right (by decide) (by omega))) hz.2
  simp [s,r,z (List.mem_range.mp m) (Bool.eq_false_iff.mpr h)]

theorem checkWitnesses_ok {db W k} (h : checkWitnesses db W k) : Trusted 5 db W k := by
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
