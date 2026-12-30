import Beavers.Tight

/-! Pair private assignments so every possible pivot, including the output
of a single OR gate, either splits a pair or is constant on all pairs.
Count pairs touched by a clause, with a bonus for covering every point. -/
namespace Beavers.Pairs
open Classical

abbrev Pair := Bool → Assignment

def Touch (C : Clause) (p : Pair) : Prop := ∃ b, ¬ Sat (p b) C
def All (P : List Pair) (C : Clause) := ∀ p ∈ P, ∀ b, ¬ Sat (p b) C
noncomputable def count (P : List Pair) (C : Clause) :=
  (P.filter fun p => decide (Touch C p)).length
noncomputable def weight (P : List Pair) (C : Clause) :=
  count P C + if All P C then 1 else 0

def Split (P : List Pair) (test : Assignment → Bool) :=
  (∃ p ∈ P, test (p false) ≠ test (p true)) ∨
  (∃ b, ∀ p ∈ P, ∀ a, test (p a) = b)

private theorem full {P C} (h : All P C) : count P C = P.length := by
  have eq : P.filter (fun p => decide (Touch C p)) = P :=
    List.filter_eq_self.mpr fun p m => decide_eq_true ⟨false,h p m false⟩
  exact congrArg List.length eq

private theorem left {v C D i} (t : ¬ Sat v (resolve C D i)) (e : v i = false) :
    ¬ Sat v C := by
  rintro ⟨l,p,q⟩
  exact t ⟨l,Or.inl ⟨p,by rintro rfl; simp [e] at q⟩,q⟩

private theorem right {v C D i} (t : ¬ Sat v (resolve C D i)) (e : v i = true) :
    ¬ Sat v D := by
  rintro ⟨l,p,q⟩
  exact t ⟨l,Or.inr ⟨p,by rintro rfl; simp [e] at q⟩,q⟩

private theorem meet (P) (C D i) :
    count P (resolve C D i) + (if ∃ p ∈ P, Touch C p ∧ Touch D p then 1 else 0) ≤
    count P C + count P D := by
  induction P with
  | nil => simp [count]
  | cons p P ih =>
    have t : Touch (resolve C D i) p → Touch C p ∨ Touch D p := by
      rintro ⟨b,h⟩
      cases e : p b i
      · exact Or.inl ⟨b,left h e⟩
      · exact Or.inr ⟨b,right h e⟩
    by_cases c : Touch C p <;> by_cases d : Touch D p <;>
      by_cases r : Touch (resolve C D i) p <;> simp [count,c,d,r] at ih t ⊢ <;> omega

theorem subadditive {P} (cross : ∀ i, Split P (fun v => v i)) (C D i) :
    weight P (resolve C D i) ≤ weight P C + weight P D := by
  have t := meet P C D i
  unfold weight
  by_cases a : All P (resolve C D i)
  · rcases cross i with ⟨p,m,n⟩ | ⟨b,h⟩
    · have eq : p false i ≠ p true i := n
      have ex : ∃ p ∈ P, Touch C p ∧ Touch D p := by
        cases e : p false i
        · exact ⟨p,m,⟨false,left (a p m _) e⟩,true,right (a p m _) (by simp [e] at eq; exact eq)⟩
        · exact ⟨p,m,⟨true,left (a p m _) (by simp [e] at eq; exact eq)⟩,false,right (a p m _) e⟩
      simp only [ex,a,↓reduceIte] at t ⊢
      omega
    · cases b
      · have : All P C := fun p m j => left (a p m j) (h p m j)
        simp only [this,a,↓reduceIte]; omega
      · have : All P D := fun p m j => right (a p m j) (h p m j)
        simp only [this,a,↓reduceIte]; omega
  simp only [a,↓reduceIte]; omega

def extend (x y : Lit) (z : Nat) (p : Pair) : Pair :=
  fun a => setVar (p a) z (litVal (p a) x || litVal (p a) y)

theorem gate {P F} (two : 2 ≤ P.length)
    (one : ∀ C ∈ F, count P C ≤ 1)
    (cross : ∀ x y, Split P (fun v => litVal v x || litVal v y)) :
    GateWeight F P.length := by
  intro x y z fresh u v
  let Q := P.map (extend x y z)
  have size : Q.length = P.length := List.length_map _
  have splitQ (i) : Split Q (fun w => w i) := by
    have lift {f} (t : Split P f) (eq : ∀ p b, extend x y z p b i = f (p b)) :
        Split Q (fun w => w i) := by
      rcases t with ⟨p,m,n⟩ | ⟨b,h⟩
      · exact Or.inl ⟨_,List.mem_map_of_mem m,by simpa only [eq] using n⟩
      · right
        refine ⟨b,?_⟩
        intro p m j
        obtain ⟨q,a,rfl⟩ := List.mem_map.mp m
        simpa only [eq] using h q a j
    by_cases e : i = z
    · exact lift (cross x y) (by simp [extend,setVar,e])
    · exact lift (cross (i,true) (i,true)) (by simp [extend,setVar,e,litVal])
  have alone (C) (c : C ∈ F) : count Q C ≤ 1 := by
    have le : count Q C ≤ count P C := by
      have h (p) : Touch C (extend x y z p) → Touch C p := by
        rintro ⟨b,n⟩
        exact ⟨b,fun s => n (sat_set s (fun a t => fresh ⟨C,c,a,t⟩))⟩
      unfold Q
      clear splitQ size two cross one
      induction P with
      | nil => simp [count]
      | cons p P ih =>
        have := h p
        by_cases a : Touch C (extend x y z p) <;> by_cases b : Touch C p <;>
          simp [count,a,b] at ih this ⊢ <;> omega
    exact Nat.le_trans le (one C c)
  refine ⟨weight Q,⟨?_,subadditive splitQ⟩,?_,?_⟩
  · intro C c
    have := alone C c
    have n : ¬ All Q C := fun h => by have := full h; omega
    simpa [weight,n] using this
  · have t : All Q empty := by simp [All,Sat,empty]
    simp [weight,t,full t,size]
  · intro C c
    have none : count Q C = 0 := by
      have eq : (Q.filter fun p => decide (Touch C p)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro p m
        obtain ⟨a,t⟩ := List.mem_filter.mp m
        obtain ⟨q,b,rfl⟩ := List.mem_map.mp a
        obtain ⟨i,n⟩ := of_decide_eq_true t
        exact n (sat_gates (q i) u v C c)
      exact congrArg List.length eq
    have n : ¬ All Q C := fun h => by have := full h; omega
    simp [weight,n,none]

end Beavers.Pairs
