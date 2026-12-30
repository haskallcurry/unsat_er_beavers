import Std

/-! Extended resolution with set-valued clauses and reusable lines. -/
namespace Beavers

abbrev Lit := Nat × Bool
abbrev Clause := Lit → Prop
abbrev CNF := List Clause
abbrev Assignment := Nat → Bool

def empty : Clause := fun _ => False
def Sat (v : Assignment) (C : Clause) := ∃ l, C l ∧ v l.1 = l.2
def Models (v : Assignment) (F : CNF) := ∀ C ∈ F, Sat v C
def Unsat (F : CNF) := ∀ v, ¬ Models v F
def Uses (F : CNF) (i : Nat) := ∃ C ∈ F, ∃ b, C (i,b)
def Bounded (F : CNF) (n : Nat) := ∀ i, Uses F i → i < n

def resolve (C D : Clause) (i : Nat) : Clause :=
  fun l => (C l ∧ l ≠ (i,true)) ∨ (D l ∧ l ≠ (i,false))

def clause (ls : List Lit) : Clause := fun l => l ∈ ls

def negate (l : Lit) : Lit := (l.1,!l.2)
def litVal (v : Assignment) (l : Lit) : Bool := v l.1 == l.2

@[simp] theorem negate_negate (l : Lit) : negate (negate l) = l := by simp [negate]
@[simp] theorem litVal_negate (v : Assignment) (l : Lit) :
    litVal v (negate l) = !(litVal v l) := by
  cases h : v l.1 <;> cases b : l.2 <;> simp [litVal,negate,h,b]

/-- A fresh variable names the disjunction of two signed literals. -/
def gates (x y : Lit) (z : Nat) : CNF :=
  [clause [(z,false),x,y],
   clause [(z,true),negate x], clause [(z,true),negate y]]

/-- The two indices count resolutions and introductions separately. -/
inductive Derive (F : CNF) : CNF → Nat → Nat → Prop
  | start : Derive F F 0 0
  | res {G r e C D i} : Derive F G r e →
      C ∈ G → D ∈ G → C (i,true) → D (i,false) →
      Derive F (resolve C D i :: G) (r+1) e
  | ext {G r e} (x y : Lit) (z : Nat) : Derive F G r e →
      ¬ Uses G z → z ≠ x.1 → z ≠ y.1 →
      Derive F (gates x y z ++ G) r (e+1)

def Refutes (F : CNF) (k : Nat) :=
  ∃ G r e, Derive F G r e ∧ empty ∈ G ∧ r + e ≤ k

theorem Derive.subset {F G r e} (d : Derive F G r e) : F ⊆ G := by
  induction d with
  | start => exact List.Subset.refl _
  | res _ _ _ _ _ ih => exact List.Subset.trans ih (List.subset_cons_of_subset _ (List.Subset.refl _))
  | ext _ _ _ _ _ _ _ ih => exact List.Subset.trans ih (List.subset_append_right _ _)

theorem Derive.trans {F G H r e s t} (a : Derive F G r e) (b : Derive G H s t) :
    Derive F H (r+s) (e+t) := by
  induction b with
  | start => exact a
  | res _ c d p q ih => exact ih.res c d p q
  | ext x y z _ f u v ih => exact ih.ext x y z f u v

def setVar (v : Assignment) (i : Nat) (b : Bool) : Assignment :=
  fun j => if j = i then b else v j

theorem sat_set {v C i b} (h : Sat v C) (fresh : ∀ a, ¬ C (i,a)) :
    Sat (setVar v i b) C := by
  obtain ⟨⟨j,a⟩,hj,hv⟩ := h
  have ne : j ≠ i := by rintro rfl; exact fresh a hj
  exact ⟨(j,a),hj,by simpa [setVar,ne] using hv⟩

theorem sat_resolve {v C D} (i : Nat) (c : Sat v C) (d : Sat v D) :
    Sat v (resolve C D i) := by
  cases h : v i with
  | false =>
    obtain ⟨l,p,q⟩ := c
    exact ⟨l,Or.inl ⟨p,by rintro rfl; simp [h] at q⟩,q⟩
  | true =>
    obtain ⟨l,p,q⟩ := d
    exact ⟨l,Or.inr ⟨p,by rintro rfl; simp [h] at q⟩,q⟩

theorem sat_gates (v : Assignment) {x y : Lit} {z : Nat} (u : z ≠ x.1) (w : z ≠ y.1) :
    Models (setVar v z (litVal v x || litVal v y)) (gates x y z) := by
  intro C h
  simp [gates] at h
  rcases h with rfl | rfl | rfl
  · by_cases a : v x.1 = x.2
    · exact ⟨x,by simp [clause],by simp [setVar,Ne.symm u,a]⟩
    by_cases b : v y.1 = y.2
    · exact ⟨y,by simp [clause],by simp [setVar,Ne.symm w,b]⟩
    exact ⟨(z,false),by simp [clause],by simp [setVar,litVal,a,b]⟩
  · by_cases a : v x.1 = x.2
    · exact ⟨(z,true),by simp [clause],by simp [setVar,litVal,a]⟩
    exact ⟨negate x,by simp [clause],by simp [setVar,negate,Ne.symm u,Bool.eq_not_of_ne a]⟩
  · by_cases b : v y.1 = y.2
    · exact ⟨(z,true),by simp [clause],by simp [setVar,litVal,b]⟩
    exact ⟨negate y,by simp [clause],by simp [setVar,negate,Ne.symm w,Bool.eq_not_of_ne b]⟩

/-- A requested list of final lines can be supported by at most one extra
input per resolution. Introductions can always be satisfied by extending v. -/
theorem Derive.support {F G r e} (d : Derive F G r e) (L : CNF) (sub : L ⊆ G) :
    ∃ S : CNF, S ⊆ F ∧ S.length ≤ L.length + r ∧
      ∀ v, Models v S → ∃ w, Models w L := by
  classical
  induction d generalizing L with
  | start => exact ⟨L,sub,by omega,fun v h => ⟨v,h⟩⟩
  | @res G r e C D i _ c d _ _ ih =>
    let R := resolve C D i
    by_cases hr : R ∈ L
    · let T := L.filter (fun A => decide (A ≠ R))
      have ht : T ⊆ G := by
        intro A ha
        obtain ⟨a,b⟩ := List.mem_filter.mp ha
        exact (List.mem_cons.mp (sub a)).resolve_left (of_decide_eq_true b)
      have lt : T.length < L.length := by
        apply Nat.lt_of_not_ge
        intro ge
        have eq : T = L := List.filter_sublist.eq_of_length_le ge
        have : R ∈ T := by rw [eq]; exact hr
        simp [T] at this
      obtain ⟨S,s,k,f⟩ := ih (C :: D :: T) (by simp [List.cons_subset,c,d,ht])
      simp only [List.length_cons] at k
      refine ⟨S,s,by omega,fun v hv => ?_⟩
      obtain ⟨w,m⟩ := f v hv
      refine ⟨w,fun A a => ?_⟩
      by_cases eq : A = R
      · rw [eq]; exact sat_resolve i (m C (by simp)) (m D (by simp))
      · exact m A (by simp [T,a,eq])
    · obtain ⟨S,s,k,f⟩ := ih L (by
        intro A a
        exact (List.mem_cons.mp (sub a)).resolve_left (by rintro rfl; exact hr a))
      exact ⟨S,s,by omega,f⟩
  | @ext G r e x y z _ fresh u w ih =>
    let T := L.filter (fun A => decide (A ∈ G))
    obtain ⟨S,s,k,f⟩ := ih T (fun _ a => of_decide_eq_true (List.mem_filter.mp a).2)
    have lt : T.length ≤ L.length := List.length_filter_le ..
    refine ⟨S,s,by omega,fun v hv => ?_⟩
    obtain ⟨a,m⟩ := f v hv
    refine ⟨setVar a z (litVal a x || litVal a y),fun C c => ?_⟩
    rcases List.mem_append.mp (sub c) with g | g
    · exact sat_gates a u w C g
    · exact sat_set (m C (by simp [T,c,g])) (fun b h => fresh ⟨C,g,b,h⟩)

theorem Derive.core {F G r e} (d : Derive F G r e) (h : empty ∈ G) :
    ∃ S : CNF, S ⊆ F ∧ S.length ≤ r+1 ∧ Unsat S := by
  obtain ⟨S,s,k,f⟩ := d.support [empty] (by simpa)
  simp at k
  refine ⟨S,s,by omega,fun v m => ?_⟩
  obtain ⟨w,t⟩ := f v m
  obtain ⟨_,p,_⟩ := t empty (by simp)
  exact p

theorem sound {F k} (h : Refutes F k) : Unsat F := by
  obtain ⟨_,_,_,d,a,_⟩ := h
  obtain ⟨_,s,_,u⟩ := d.core a
  exact fun v m => u v (fun C c => m C (s c))

end Beavers
