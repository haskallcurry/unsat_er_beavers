import Beavers.ProjectionCost
import Beavers.Resolution

/-! Resolve each block against its k triggers. This excludes the
corresponding choice of symbols. Branch on the selection clauses to
combine the exclusions in a complete q-way tree. -/
namespace Beavers.Projection
open Classical

private theorem fan {α : Type} {F : CNF} {E : Clause} (input : E ∈ F)
    (ids : α → Nat) (b : Bool) (r : Nat) (A : Clause) (L : List α)
    (cov : ∀ l, E l → A l ∨ ∃ i ∈ L, l = (ids i,b))
    (p : ∀ i ∈ L, Prove F (add (ids i,!b) A) r) :
    Prove F A (L.length * (r+1)) := by
  induction L generalizing A with
  | nil =>
    apply Prove.leaf input
    intro l h
    simpa using cov l h
  | cons i L ih =>
    have u := ih (add (ids i,b) A) (by
      intro l h
      rcases cov l h with s | ⟨j,m,e⟩
      · exact .inl (.inr s)
      rcases List.mem_cons.mp m with rfl | m
      · exact .inl (.inl e)
      exact .inr ⟨_,m,e⟩) (by
      intro j m
      obtain ⟨G,t,C,d,c,a,z⟩ := p j (List.mem_cons_of_mem _ m)
      refine ⟨G,t,C,d,c,?_,z⟩
      intro l h
      exact (a l h).elim Or.inl (fun w => Or.inr (Or.inr w)))
    have v := p i List.mem_cons_self
    rw [List.length_cons,Nat.succ_mul]
    cases b
    · exact (Prove.split v u).mono (by omega)
    exact (Prove.split u v).mono (by omega)

variable {k q : Nat} [NeZero q]

theorem exclude (w : Word k q) (A : Clause) (h : ∀ i, A (x i (w i),false)) :
    Prove (formula k q) A k := by
  have t := fan (block_mem w) (fun i => y i w) false 0 A (List.finRange k) (by
    intro l p
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp p
    exact .inr ⟨j,m,rfl⟩) (by
    intro i _
    apply Prove.leaf (trigger_mem (key_iff.mpr (cut_self i w)))
    intro l m
    rcases List.mem_cons.mp m with rfl | u
    · left; simp
    obtain ⟨j,v,rfl⟩ := List.mem_map.mp u
    have ne := other_iff.mp v
    right; simpa [cut,put,ne] using h j)
  simpa using t

def tree (k q : Nat) : Nat → Nat
  | 0 => k
  | t+1 => q * (tree k q t + 1)

private theorem choose_symbols (L : List (Fin k)) (A : Clause)
    (w : Word k q) (h : ∀ i, i ∉ L → A (x i (w i),false)) :
    Prove (formula k q) A (tree k q L.length) := by
  induction L generalizing A w with
  | nil => exact exclude w A (by simpa using h)
  | cons i L ih =>
    rw [List.length_cons,tree]
    have t := fan (select_mem q i) (x i) true (tree k q L.length) A (List.finRange q)
      (by
        intro l p
        obtain ⟨j,a,rfl⟩ := List.mem_map.mp p
        exact .inr ⟨j,a,rfl⟩) (by
        intro a _
        apply ih _ (put i a w)
        intro j b
        by_cases c : j = i
        · left; simp [c,put]
        right
        simpa [put,c] using h j (by simp [b,c]))
    simpa using t

theorem ordinary (k q) [NeZero q] : Resolution.Refutes (formula k q) (tree k q k) := by
  have t := choose_symbols (List.finRange k) empty (q := q) (fun _ => 0) (by
    intro i a; exact False.elim (a (List.mem_finRange _)))
  rw [List.length_finRange] at t
  exact t

omit [NeZero q] in
theorem tree_le (k : Nat) (big : 2 ≤ q) (t : Nat) :
    tree k q t + 2 ≤ q^t * (k+2) := by
  induction t with
  | zero => simp [tree]
  | succ t ih =>
    rw [tree,Nat.pow_succ,Nat.mul_comm _ q,Nat.mul_assoc]
    have := Nat.mul_le_mul_left q ih
    rw [Nat.mul_add,Nat.mul_two] at this
    rw [Nat.mul_add,Nat.mul_one]
    omega

end Beavers.Projection
