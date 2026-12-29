import Beavers.GateReuse
import Beavers.Number

/-! Resolution with a cost of zero for tautologies and one for other leaves.
A weight can be obtained by minimizing the cost of a derivation. -/
namespace Beavers.TreeGate
open Classical

def Taut (C : Clause) := ∃ i, C (i,true) ∧ C (i,false)

noncomputable def fee (C : Clause) := if Taut C then 0 else 1

variable {G : CNF} {A B C : Clause}

theorem fee_le (C) : fee C ≤ 1 := by unfold fee; split <;> decide

theorem fee_mono (s : ∀ l, A l → B l) : fee B ≤ fee A := by
  by_cases a : Taut A
  · obtain ⟨i,p,q⟩ := a
    have h : Taut B := ⟨i,s _ p,s _ q⟩
    simp [fee,h]
  simpa [fee,a] using fee_le B

@[simp] theorem fee_empty : fee empty = 1 := by simp [fee,Taut,empty]

/-- A tautological parent can be skipped. If the conclusion is not
tautological, it contains the other parent. -/
private theorem skip {i : Nat} {b : Bool} (a : Taut A) (c : ¬ Taut C)
    (left : ∀ l, A l → l ≠ (i,b) → C l)
    (right : ∀ l, B l → l ≠ (i,!b) → C l) : ∀ l, B l → C l := by
  obtain ⟨j,p,q⟩ := a
  by_cases eq : j = i
  · subst j
    intro l h
    by_cases ne : l = (i,!b)
    · subst l; apply left
      · cases b
        · exact p
        · exact q
      · cases b <;> simp
    exact right l h ne
  exact False.elim (c ⟨j,left _ p (by simp [eq]),left _ q (by simp [eq])⟩)

theorem weighted_step {i} (a : Holds G A) (b : Holds G B)
    (left : ∀ l, A l → l ≠ (i,true) → C l)
    (right : ∀ l, B l → l ≠ (i,false) → C l) :
    ∃ J t, Derive G J t 0 ∧ Holds J C ∧ t + fee C ≤ fee A + fee B := by
  by_cases c : Taut C
  · exact ⟨_,0,.start,Or.inl c,by simp [fee,c]⟩
  by_cases x : Taut A
  · have s := skip x c left right
    have := fee_mono s
    exact ⟨_,0,.start,b.mono s,by omega⟩
  by_cases y : Taut B
  · have s := skip y c right left
    have := fee_mono s
    exact ⟨_,0,.start,a.mono s,by omega⟩
  obtain ⟨J,t,d,h,k⟩ := simulate_step a b left right
  exact ⟨_,_,d,h,by simp [fee,x,y,c]; omega⟩

/-- Construct the least subadditive weight from a family of proof budgets. -/
theorem minimize (P : Clause → Nat → Prop)
    (ex : ∀ C, ∃ t, P C t)
    (res : ∀ {C D s t}, P C s → P D t → ∀ i, P (resolve C D i) (s+t)) :
    ∃ w, Reuse.Subadditive w ∧ ∀ C, P C (w C) ∧ ∀ j, P C j → w C ≤ j := by
  let w (C) := choose (least_exists (ex C))
  have ok (C) : P C (w C) ∧ ∀ j, P C j → w C ≤ j :=
    choose_spec (least_exists (ex C))
  exact ⟨w,fun C D i => (ok _).2 _ (res (ok C).1 (ok D).1 i),ok⟩

end Beavers.TreeGate
