import Beavers.StrategySize
import Beavers.StrategySparse
import Beavers.TseitinStrategy
import Beavers.TseitinExpander

/-! A family with a lower bound exponential in the input literal count
when the number of signed introductions is at most a fixed positive
fraction of that count. Both clause width and variable degree are at
most three. There is no bound on the number of uses of an output. -/
namespace Beavers
open Classical

theorem LocalStrategy.variables {F n k} (h : LocalStrategy F k) (f : Bounded F n) (u : Unsat F) :
    k < n := by
  apply Nat.lt_of_not_ge
  intro le
  obtain ⟨v,g⟩ := h.start
  obtain ⟨w,a,_⟩ := h.move (T := List.range n) g (by simpa using le)
  exact u w (fun C c => h.safe a C c (fun l m => List.mem_range.mpr (f _ ⟨C,c,l.2,m⟩)))

namespace Tseitin

variable {k t : Nat}

/-- A linear budget for the local strategy on minimally unsatisfiable
width-three formulas with at most three occurrences per variable. -/
theorem sparse (p : 0 < k) :
    ∃ n m F, k < n ∧ m ≤ 12100000*k ∧ Eligible n m F ∧ WidthDegree3 n F ∧
      Nonempty (LocalStrategy F k) := by
  let s := k * cap
  have pos : 0 < s := Nat.mul_pos p (by decide)
  obtain ⟨E,v,h,a,g,l⟩ := graph pos
  let strat : LocalStrategy (formula s E) k := cnfStrategy pos h a g (Nat.le_refl _)
  obtain ⟨n,m,F,_,c,e,w,⟨q⟩⟩ := strat.core (unsat pos v) (bounded g s)
    (b := 3) (fun _ m => (short g m).width)
  obtain ⟨G,f,r,⟨z⟩⟩ := q.sparse e w
  refine ⟨_,_,G,z.variables f.bound f.unsat,?_,f,r,⟨z⟩⟩
  have lc : literalCount n F ≤ F.length * 3 := Averaging.upper w
  rw [e.size] at lc
  have := Factor.excess_le n F
  have := clause_count s E
  have eq : s = k * 1312 := rfl
  omega

/-- An explicit (unoptimized) constant for the literal bound. -/
def factor : Nat := 3600000000000000

/-- In a proof with e introductions and r resolutions, r ≥ 2^t (2/3)^e.
The formulas have between t and a constant times t literal occurrences. -/
theorem tradeoff (p : 0 < t) :
    ∃ n m F, t < n ∧ Eligible n m F ∧ WidthDegree3 n F ∧ literalCount n F ≤ factor*t ∧
      ∀ G r e, Derive F G r e → empty ∈ G → 2^(t+e) ≤ 3^e*r := by
  let b := 48400000*t
  have h : 0 < 2*b := by unfold b; omega
  obtain ⟨n,m,F,j,l,e,w,⟨s⟩⟩ := sparse h
  have u := e.core.tarsi
  rw [List.length_range,e.size] at u
  have a := w.literal_bounds.2
  rw [e.size] at a
  refine ⟨n,m,F,by unfold b at j; omega,e,w,?_,?_⟩
  · unfold factor
    unfold b at l
    omega
  intro G r k d z
  exact s.tradeoff (d := 48400000) (b := b) e.bound (by omega)
    (fun C c => Nat.lt_of_le_of_lt (w.1 C c) (by unfold b; omega))
    (by omega) (by unfold b; omega) d z

/-- A fixed fraction of the literal count is permitted as an introduction
budget. For all proofs within it the resolution count is exponential. -/
theorem few_introductions (p : 0 < t) :
    ∃ n m F, t < n ∧ Eligible n m F ∧ WidthDegree3 n F ∧ literalCount n F ≤ 2*factor*t ∧
      ∀ G r e, Derive F G r e → empty ∈ G → e ≤ t → 2^t ≤ r := by
  obtain ⟨n,m,F,j,f,w,l,h⟩ := tradeoff (by omega : 0 < 2*t)
  refine ⟨n,m,F,by omega,f,w,by unfold factor at l ⊢; omega,?_⟩
  intro G r e d z le
  have q : 3^e * 2^t ≤ 2^(2*t+e) := by
    have x : 3^e ≤ 2^(t+e) := by
      apply Nat.le_trans (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) e)
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [show 2*t+e = (t+e)+t by omega,Nat.pow_add]
    exact Nat.mul_le_mul_right _ x
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans q (h _ _ _ d z)) (Nat.pow_pos (by decide))

/-- Superlinear cost in the number of literal occurrences when at most
L/(2*factor) extension steps are allowed. The constant is independent
of both the input and the target ratio. -/
theorem superlinear_bounded (c : Nat) :
    ∃ n m F, c < n ∧ Eligible n m F ∧ WidthDegree3 n F ∧
      ∀ G r e, Derive F G r e → empty ∈ G → 2*factor*e ≤ literalCount n F →
        c * literalCount n F < r := by
  let u := 2*(c*(2*factor))+c+1
  have v : c < u := by unfold u; omega
  obtain ⟨n,m,F,j,f,w,l,h⟩ := few_introductions (by omega : 0 < 2*u)
  refine ⟨n,m,F,by omega,f,w,?_⟩
  intro G r e d z le
  have a := Nat.le_of_mul_le_mul_left (Nat.le_trans le l) (by decide : 0 < 2*factor)
  apply Nat.lt_of_lt_of_le _ (h G r e d z a)
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c l)
  rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm _ 2,Nat.two_mul u,Nat.pow_add]
  have x : 2*(c*(2*factor)) < 2^u := Nat.lt_trans (by unfold u; omega) Nat.lt_two_pow_self
  exact Nat.mul_lt_mul_of_lt_of_lt x Nat.lt_two_pow_self

end Tseitin

/-- Without introductions, the same sparse inputs witness a superlinear
resolution lower bound in literal count. -/
theorem Resolution.superlinear_literals (c : Nat) :
    ∃ n m F, c < n ∧ Eligible n m F ∧ WidthDegree3 n F ∧
      ∀ k, Resolution.Refutes F k → c * literalCount n F < k := by
  obtain ⟨n,m,F,j,f,w,h⟩ := Tseitin.superlinear_bounded c
  refine ⟨n,m,F,j,f,w,?_⟩
  intro k p
  obtain ⟨G,r,d,z,l⟩ := Resolution.refutes_iff.mp p
  exact Nat.lt_of_lt_of_le (h G r 0 d z (by simp)) l

end Beavers
