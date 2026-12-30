import Beavers.CoverDemand

/-! Soundness of the arithmetic on candidate masks. Count slots of
the target formula that have not yet been selected. Disjoint masks
have additive counts. With room for at most one more clause, taking
the intersection of its possible slots preserves a positive count. -/
namespace Beavers.Small.Cover.Query

def number (R : List Nat) (mask : Nat) := (R.filter mask.testBit).length

def Apart (x y : Nat) := ∀ i, x.testBit i → ¬ y.testBit i

private theorem apart {x y : Nat} (e : x &&& y = 0) : Apart x y := by
  intro i a b
  have t := congrArg (fun z : Nat => z.testBit i) e
  simp [Nat.testBit_and,a,b] at t

private theorem disjoint_sum {x y : Nat} (a : Apart x y) (R) :
    number R (x ||| y) = number R x + number R y := by
  induction R with
  | nil => simp [number]
  | cons i R ih =>
    have t := a i
    by_cases b : x.testBit i <;> by_cases c : y.testBit i <;>
      simp [number,Nat.testBit_or,b,c] at ih t ⊢ <;> omega

private theorem union_sum (x y : Nat) (R) :
    number R (x ||| y) + number R (x &&& y) = number R x + number R y := by
  induction R with
  | nil => simp [number]
  | cons i R ih =>
    by_cases b : x.testBit i <;> by_cases c : y.testBit i <;>
      simp [number,Nat.testBit_or,Nat.testBit_and,b,c] at ih ⊢ <;> omega

variable {width : Nat} {row : Nat → Nat × Nat} {R : List Nat}
  (ok : ∀ j, (row j).2 ≤ number R (row j).1)
include ok

private theorem reserve_ok {n s p} (pass : reserve width row s n = some p) :
    p.2 ≤ number R p.1 := by
  induction n generalizing p s with
  | zero =>
    simp [reserve] at pass
    subst p; exact Nat.zero_le _
  | succ n ih =>
    rw [reserve] at pass
    split at pass
    · contradiction
    cases h : reserve width row (s >>> width) n
    · simp [h] at pass
    rename_i r
    simp only [h,bind,Option.bind] at pass
    have t := pass
    split at t
    · rename_i e
      have u := ih h
      cases Option.some.inj t
      rw [disjoint_sum (apart (eq_of_beq e))]
      exact Nat.add_le_add (ok _) u
    contradiction

private theorem common_ok {n s g p} (pass : common width row g s n = some p)
    (room : n ≠ 0 → R.length ≤ number R g + 1) :
    0 < number R p ∧ Apart p g := by
  have pos (j) (t : ¬ ((row j).2 == 0 || (row j).1 &&& g != 0) = true) :
      0 < number R (row j).1 ∧ Apart (row j).1 g := by
    simp at t
    have := ok j
    exact ⟨by omega,apart t.2⟩
  induction n generalizing p s with
  | zero =>
    rw [common] at pass
    split at pass
    · contradiction
    cases Option.some.inj pass
    exact pos _ (by assumption)
  | succ n ih =>
    rw [common] at pass
    split at pass
    · contradiction
    rename_i t
    cases h : common width row g (s >>> width) n
    · simp [h] at pass
    rename_i u
    simp only [h,bind,Option.bind] at pass
    have e := pass
    cases Option.some.inj e
    obtain ⟨a,b⟩ := pos _ t
    have cap := room (by omega)
    obtain ⟨c,d⟩ := ih h (fun _ => cap)
    let x := (row (s &&& (2^width-1))).1
    have dis : Apart (x ||| u) g := by
      intro i m
      rw [Nat.testBit_or,Bool.or_eq_true] at m
      exact m.elim (b _) (d _)
    have le : number R ((x ||| u) ||| g) ≤ R.length := List.length_filter_le ..
    rw [disjoint_sum dis] at le
    have z := union_sum x u R
    exact ⟨by unfold x at *; omega,fun i m => d i (Bool.and_eq_true_iff.mp
      (by rw [← Nat.testBit_and]; exact m)).2⟩

theorem request_ok {s k a b} (pass : (request width row s k a b).2 ≠ 0) (len : R.length ≤ k) :
    0 < number R (request width row s k a b).1 := by
  unfold request at *
  split at pass
  · contradiction
  rename_i r h
  have := reserve_ok ok h
  split at pass
  · contradiction
  rename_i t
  split at pass
  · contradiction
  rename_i u e
  simp at t
  have p := common_ok ok e (by intro n; have := t n; omega)
  simp only [show (b != 0 && decide (r.2+1 < k)) = false from
    Bool.eq_false_iff.mpr (by simpa using t),Bool.false_eq_true,↓reduceIte,p.1]

end Beavers.Small.Cover.Query
