import Beavers.Budget
import Beavers.Polarity

namespace Beavers

theorem Prove.enlarge {F A k} (h : Prove F A k) {B : Clause}
    (sub : ∀ l, A l → B l) : Prove F B k := by
  obtain ⟨G,r,C,d,c,a,t⟩ := h
  exact ⟨G,r,C,d,c,fun l p => sub l (a l p),t⟩

namespace Cycle

def edge (i j : Nat) : Clause := clause [(i,false),(j,true)]

def wide (n : Nat) (b : Bool) : Clause := fun l => l.1 < n ∧ l.2 = b

/-- On n+1 variables, demand a nonconstant assignment on a directed cycle. -/
def formula (n : Nat) : CNF :=
  wide (n+1) true :: wide (n+1) false :: edge n 0 ::
  (List.range n).map fun i => edge i (i+1)

@[simp] theorem length (n) : (formula n).length = n+3 := by simp [formula]

theorem bounded (n) : Bounded (formula n) (n+1) := by
  rintro i ⟨C,c,b,p⟩
  simp [formula] at c
  rcases c with rfl | rfl | rfl | ⟨j,h,rfl⟩
  · exact p.1
  · exact p.1
  · simp [edge,clause] at p; omega
  · simp [edge,clause] at p; omega

theorem retains (n) (b : Bool) : Retains (formula n) b (List.range (n+1)) := by
  intro C c no i m
  have mixed (x y) : Sat (fun _ => !b) (edge x y) := by
    cases b
    · exact ⟨(y,true),by simp [edge,clause],rfl⟩
    · exact ⟨(x,false),by simp [edge,clause],rfl⟩
  have full (a) (h : ¬ Sat (fun _ => !b) (wide (n+1) a)) : wide (n+1) a (i,b) := by
    have ne : (!b) ≠ a := fun e => h ⟨(0,a),⟨Nat.zero_lt_succ _,rfl⟩,e⟩
    exact ⟨List.mem_range.mp m,by cases b <;> cases a <;> simp at ne ⊢⟩
  simp [formula] at c
  rcases c with rfl | rfl | rfl | ⟨j,_,rfl⟩
  · exact full _ no
  · exact full _ no
  · exact False.elim (no (mixed _ _))
  · exact False.elim (no (mixed _ _))

/-- Remove positive literals in the order 1,2,...,n. -/
private theorem positive (n t) (h : t ≤ n) :
    Prove (formula n) (fun l => l.2 = true ∧ l.1 ≤ n ∧ (l.1 = 0 ∨ t < l.1)) t := by
  induction t with
  | zero =>
    apply Prove.leaf (C := wide (n+1) true) (by simp [formula])
    rintro ⟨j,a⟩ ⟨p,q⟩
    simp at p q ⊢
    grind
  | succ t ih =>
    let j := if t+1 = n then 0 else t+2
    have e : edge (t+1) j ∈ formula n := by
      by_cases eq : t+1 = n
      · simp [formula,j,eq]
      · simp only [formula,List.mem_cons,List.mem_map]
        exact Or.inr (Or.inr (Or.inr ⟨t+1,List.mem_range.mpr (by omega),by simp [j,eq]⟩))
    apply Prove.split (i := t+1) (k := t) (j := 0)
    · apply (ih (by omega)).enlarge
      rintro ⟨i,a⟩ ⟨p,q,r⟩
      simp [add] at p q r ⊢
      grind
    · apply Prove.leaf e
      rintro l p
      simp [edge,clause] at p
      rcases p with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl,by simp [j]; split <;> omega,by simp [j]; split <;> omega⟩

/-- Remove negative literals in the reverse order. -/
private theorem negative (n t) (h : t ≤ n) :
    Prove (formula n) (fun l => l.2 = false ∧ l.1 ≤ n-t) t := by
  induction t with
  | zero =>
    apply Prove.leaf (C := wide (n+1) false) (by simp [formula])
    rintro ⟨j,a⟩ ⟨p,q⟩
    exact ⟨q,Nat.le_of_lt_succ p⟩
  | succ t ih =>
    let i := n-(t+1)
    have e : edge i (i+1) ∈ formula n := by
      simp only [formula,List.mem_cons,List.mem_map]
      exact Or.inr (Or.inr (Or.inr ⟨i,List.mem_range.mpr (by unfold i; omega),rfl⟩))
    rw [show t+1 = 0+t+1 by omega]
    apply Prove.split (i := i+1) (k := 0) (j := t)
    · apply Prove.leaf e
      rintro l p
      simp [edge,clause] at p
      rcases p with rfl | rfl
      · exact Or.inr ⟨rfl,by simp [i]⟩
      · exact Or.inl rfl
    · apply (ih (by omega)).enlarge
      rintro ⟨j,a⟩ ⟨p,q⟩
      simp [add,i] at p q ⊢
      grind

theorem upper (n) : Refutes (formula n) (2*n+1) := by
  rw [Nat.two_mul]
  apply Prove.finish
  apply Prove.split (i := 0)
  · apply (positive n n (by omega)).enlarge
    rintro ⟨i,a⟩ ⟨p,q,r⟩
    left; simp at p q r ⊢; grind
  · apply (negative n n (by omega)).enlarge
    rintro ⟨i,a⟩ ⟨p,q⟩
    left; simp at p q ⊢; grind

theorem minimum (n) : Minimum (formula n) (2*n+1) := by
  refine ⟨upper n,fun k p => ?_⟩
  have := polarity_lower (retains n true) (retains n false) p
  omega

theorem budget_lower {n m t} (hn : t+1 ≤ n) (hm : t+3 ≤ m) : 2*t+1 ≤ Budget.B n m := by
  have e : Budget.Eligible n m (formula t) :=
    ⟨fun i p => Nat.lt_of_lt_of_le (bounded t i p) hn,by simpa using hm,sound (upper t)⟩
  exact (minimum t).2 _ ((Budget.B_spec n m).1 _ e)

end Cycle
end Beavers
