import Beavers.LiteralBounds
import Beavers.Factor

/-! The two nonnegative sums count the local changes needed to bound
both the width of every clause and the degree of every variable by three. -/
namespace Beavers
open Classical Small

variable {F G : CNF} {n m : Nat} {C : Clause}

namespace Factor

noncomputable def widthExcess (n : Nat) (F : CNF) :=
  (F.map fun C => literalWidth n C - 3).sum

noncomputable def degreeExcess (n : Nat) (F : CNF) :=
  ((List.range n).map fun i => degree F i - 3).sum

noncomputable def excess (n : Nat) (F : CNF) := widthExcess n F + degreeExcess n F

theorem excess_le (n F) : excess n F ≤ 2 * literalCount n F := by
  have aux {α} (L : List α) (f : α → Nat) :
      (L.map fun x => f x - 3).sum ≤ (L.map f).sum := by
    induction L with
    | nil => exact Nat.le_refl _
    | cons x L ih => exact Nat.add_le_add (Nat.sub_le _ _) ih
  have a : widthExcess n F ≤ literalCount n F := aux F (literalWidth n)
  have b : degreeExcess n F ≤ literalCount n F := by
    rw [literalCount_degrees]
    exact aux _ _
  unfold excess; omega

theorem sum_perm {α} {L K : List α} (p : L.Perm K) (f : α → Nat) :
    (L.map f).sum = (K.map f).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem degree_perm (p : F.Perm G) (i) : degree F i = degree G i :=
  by unfold degree freq; rw [(p.filter _).length_eq,(p.filter _).length_eq]

theorem excess_perm (p : F.Perm G) (n) : excess n F = excess n G := by
  unfold excess widthExcess degreeExcess
  rw [sum_perm p]
  simp only [degree_perm p]

theorem absent (b : Bounded F n) : ¬ Uses F n := fun h => Nat.lt_irrefl _ (b n h)

theorem width_old (h : ∀ b, ¬ C (n,b)) : literalWidth (n+1) C = literalWidth n C := by
  simp [literalWidth_succ,h]

theorem degree_fresh (h : ¬ Uses F n) : degree F n = 0 := by
  have := mt degree_pos.mp h
  omega

theorem old_count (h : ¬ Uses F n) : literalCount (n+1) F = literalCount n F := by
  rw [literalCount_succ]
  rw [degree_fresh h,Nat.add_zero]

theorem old_widthExcess (h : ¬ Uses F n) : widthExcess (n+1) F = widthExcess n F := by
  unfold widthExcess
  exact congrArg List.sum (List.map_congr_left (fun D d =>
    congrArg (· - 3) (width_old (fun b t => h ⟨D,d,b,t⟩))))

theorem widthExcess_cons (n C F) :
    widthExcess n (C :: F) = (literalWidth n C - 3) + widthExcess n F := rfl

theorem degreeExcess_succ (n F) : degreeExcess (n+1) F =
    degreeExcess n F + (degree F n - 3) := by
  simp [degreeExcess,List.range_succ]

theorem degreeExcess_congr (h : ∀ i < n, degree F i = degree G i) :
    degreeExcess n F = degreeExcess n G := by
  unfold degreeExcess
  exact congrArg List.sum (List.map_congr_left (fun i a =>
    congrArg (· - 3) (h i (List.mem_range.mp a))))

theorem degreeExcess_drop {j} (lt : j < n) (big : 3 < degree F j)
    (loss : degree F j = degree G j + 1)
    (same : ∀ i < n, i ≠ j → degree F i = degree G i) :
    degreeExcess n F = degreeExcess n G + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [degreeExcess_succ,degreeExcess_succ]
    by_cases eq : j = n
    · subst j
      have := degreeExcess_congr (n := n) (F := F) (G := G)
        (fun i h => same i (by omega) (by omega))
      omega
    have := ih (by omega) (fun i lt => same i (by omega))
    have := same n (by omega) (Ne.symm eq)
    omega

theorem freq_cons (l C F) :
    freq (C :: F) l = freq F l + (if C l then 1 else 0) := by
  by_cases a : C l <;> simp [freq,a]

theorem freq_fresh (h : ¬ Uses F n) (b) : freq F (n,b) = 0 := by
  have a := degree_fresh h
  unfold degree at a
  cases b <;> omega

/-- Count a disjoint insertion into a clause. -/
theorem width_add {x : Lit} (b : ∀ l, C l → l.1 < n) (a : x.1 < n) (no : ¬ C x) :
    literalWidth n (add x C) = literalWidth n C + 1 := by
  obtain ⟨L,nd,h,rfl,e⟩ := literalWidth_list b
  rw [cons,← e]
  exact literalWidth_eq (L := x :: L) (List.nodup_cons.mpr ⟨no,nd⟩)
    (by simpa using And.intro a h) (fun _ => Iff.rfl)

theorem width_fresh (b : ∀ l, C l → l.1 < n) (u : Bool) :
    literalWidth (n+1) (add (n,u) C) = literalWidth n C + 1 := by
  have ne (v) : ¬ C (n,v) := fun h => Nat.lt_irrefl _ (b _ h)
  rw [width_add (fun l h => Nat.lt_succ_of_lt (b l h)) (Nat.lt_succ_self n) (ne u),width_old ne]

theorem width_empty (n) : literalWidth n empty = 0 :=
  literalWidth_eq (L := []) (by simp) (by simp) (by simp [empty])

/-- An individual reduction preserves the deficiency. -/
structure Step (n m : Nat) (F G : CNF) : Prop where
  eligible : Eligible (n+1) (m+1) G
  count : literalCount (n+1) G = literalCount n F + 2
  decreases : excess n F = excess (n+1) G + 1
  transfer : ∀ k, Refutes G k → Refutes F (k+3)

theorem Step.perm {H} (h : Step n m F G) (p : H.Perm F) : Step n m H G where
  eligible := h.eligible
  count := h.count.trans (congrArg (· + 2) (sum_perm p.symm (literalWidth n)))
  decreases := (excess_perm p n).trans h.decreases
  transfer k q := (h.transfer k q).perm p.symm

end Factor
end Beavers
