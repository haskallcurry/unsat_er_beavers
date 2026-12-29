import Beavers.TwinCycle

/-! A matching ordinary resolution proof for the two-cycle example.
Resolve around the shorter cycle first, then around the longer one. -/
namespace Beavers.TwinCycle

private def Loop (F : CNF) (a b : Nat) :=
  a < b ∧ ∀ i, a ≤ i → i < b → Cycle.edge i (if i+1 = b then a else i+1) ∈ F

private def band (a b : Nat) (v : Bool) (R : Clause) : Clause :=
  fun l => R l ∨ (l.2 = v ∧ a ≤ l.1 ∧ l.1 < b)

private def stage (a b t : Nat) (v : Bool) (R : Clause) : Clause :=
  fun l => add (a,v) R l ∨ (l.2 = v ∧ a < l.1 ∧ l.1 < b ∧
    if v then a+t < l.1 else l.1+t < b)

variable {F : CNF} {a b c d : Nat} {R : Clause}

/-- Retain the first literal. Eliminate positive literals in ascending
order and negative literals in descending order. -/
private theorem contract (loop : Loop F a b) {v r} (p : Prove F (band a b v R) r) :
    Prove F (add (a,v) R) (r+(b-a-1)) := by
  have pos := loop.1
  have run (t : Nat) (h : a+t < b) : Prove F (stage a b t v R) (r+t) := by
    induction t with
    | zero =>
      apply p.enlarge
      rintro ⟨i,u⟩ (s | ⟨x,y,z⟩)
      · exact Or.inl (Or.inr s)
      simp [stage,add] at x y z ⊢
      grind
    | succ t ih =>
      have prior := ih (by omega)
      cases v
      · let i := b-t-2
        have e : Cycle.edge i (i+1) ∈ F := by
          have u := loop.2 i (by unfold i; omega) (by unfold i; omega)
          simpa [show i+1 ≠ b by unfold i; omega] using u
        apply Prove.mono (k := 0+(r+t)+1) _ (by omega)
        apply Prove.split (i := i+1)
        · apply Prove.leaf e
          rintro l m
          simp [Cycle.edge,clause] at m
          rcases m with rfl | rfl
          · simp [stage,add,i]; omega
          exact Or.inl rfl
        apply prior.enlarge
        rintro ⟨j,u⟩ (m | h)
        · exact Or.inr (Or.inl m)
        simp [stage,add,i] at h ⊢
        grind
      · let i := a+t+1
        have e := loop.2 i (by unfold i; omega) (by unfold i; omega)
        apply Prove.split (i := i) (k := r+t) (j := 0)
        · apply prior.enlarge
          rintro ⟨j,u⟩ (m | h)
          · exact Or.inr (Or.inl m)
          simp [stage,add,i] at h ⊢
          grind
        apply Prove.leaf e
        rintro l m
        simp [Cycle.edge,clause] at m
        rcases m with rfl | rfl
        · exact Or.inl rfl
        simp [stage,add,i]; split <;> omega
  apply (run (b-a-1) (by omega)).enlarge
  rintro l (p | ⟨_,x,y,z⟩)
  · exact p
  split at z <;> omega

/-- Two resolutions at the first pivot leave two single-cycle clauses. -/
private theorem pair (first : Loop F a b) (second : Loop F c d)
    (wide : ∀ u v, Prove F (band a b u (band c d v empty)) 0) :
    Refutes F (4*(b-a-1)+2+2*(d-c-1)+1) := by
  have unit (v) : Prove F (add (c,v) empty) (2*(b-a-1)+1+(d-c-1)) := by
    apply contract second
    exact ((contract first (wide true v)).split (contract first (wide false v))).mono (by omega)
  exact ((unit true).split (unit false)).finish.mono (by omega)

variable {n k : Nat} (lo : 2 ≤ k) (hi : k+2 ≤ n)
include lo hi

theorem upper : Refutes (formula n k) (2*n + 2*min k (n-k) - 3) := by
  have edge (i) (p : i < n) : Cycle.edge i (next n k i) ∈ formula n k :=
    List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr p,rfl⟩)
  have left : Loop (formula n k) 0 k := by
    refine ⟨by omega,fun i _ h => ?_⟩
    simpa [next,show i+1 ≠ n by omega] using edge i (by omega)
  have right : Loop (formula n k) k n := by
    refine ⟨by omega,fun i b h => ?_⟩
    simpa [next,show i+1 ≠ k by omega] using edge i h
  have wide (u v) : Prove (formula n k) (band 0 k u (band k n v empty)) 0 := by
    have m : (!u,!v) ∈ corners := by cases u <;> cases v <;> decide
    apply Prove.leaf (C := block n k (!u,!v)) (List.mem_append_left _ (List.mem_map_of_mem m))
    rintro ⟨i,t⟩ ⟨h,p⟩
    simp [point,band,empty] at p h ⊢
    split at p <;> simp only [Bool.not_not] at p <;> grind
  by_cases le : k ≤ n-k
  · exact (pair left right wide).mono (by omega)
  have rev (v u) : Prove (formula n k) (band k n v (band 0 k u empty)) 0 := by
    apply (wide u v).enlarge
    simp only [band,empty]; grind
  exact (pair right left rev).mono (by omega)

theorem minimum : Minimum (formula n k) (2*n + 2*min k (n-k) - 3) :=
  ⟨upper lo hi,fun _ => required lo hi⟩

end Beavers.TwinCycle
