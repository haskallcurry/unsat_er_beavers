import Beavers.GateReuse

/-! A block is a list of private assignments of a single input.
A clause is charged for each block it touches. A bonus is charged
for covering a designated family of blocks completely, provided each
pivot is constant there or changes within some block of the family. -/
namespace Beavers.Reuse
open Classical

abbrev Block := List Nat
abbrev Blocks := List Block

def Touch (v : Nat → Assignment) (q : Nat → Prop) (C : Clause) (B : Block) :=
  ∃ a ∈ B, q a ∧ ¬ Sat (v a) C

def Covered (v : Nat → Assignment) (q : Nat → Prop) (C : Clause) (P : Blocks) :=
  ∀ B ∈ P, ∀ a ∈ B, q a ∧ ¬ Sat (v a) C

noncomputable def count (P : Blocks) (f : Block → Prop) :=
  (P.filter fun B => decide (f B)).length

noncomputable def charge (v : Nat → Assignment) (P Q : Blocks) (q : Nat → Prop) (C : Clause) :=
  count P (Touch v q C) + if Covered v q C Q then 1 else 0

def Crosses (Q : Blocks) (f : Nat → Bool) :=
  (∃ B ∈ Q, (∃ a ∈ B, f a = false) ∧ ∃ a ∈ B, f a = true) ∨
    (∃ b : Bool, ∀ B ∈ Q, ∀ a ∈ B, f a = b)

structure Family (v : Nat → Assignment) (P Q : Blocks) : Prop where
  sub : Q ⊆ P
  two : 2 ≤ Q.length
  nd : Q.Nodup
  cross : ∀ i, Crosses Q (fun a => v a i)

variable {v : Nat → Assignment} {P Q : Blocks} {q : Nat → Prop}

private theorem meet (P : Blocks) {f g h : Block → Prop}
    (le : ∀ B ∈ P, h B → f B ∨ g B) :
    count P h + (if ∃ B ∈ P, f B ∧ g B then 1 else 0) ≤ count P f + count P g := by
  induction P with
  | nil => simp [count]
  | cons B P ih =>
    have t := ih (fun A m => le A (List.mem_cons_of_mem _ m))
    have s := le B List.mem_cons_self
    by_cases x : f B <;> by_cases y : g B <;> by_cases z : h B <;>
      simp [count,x,y,z] at t s ⊢ <;> omega

private theorem left {a C D i} (n : ¬ Sat a (resolve C D i)) (t : a i = false) :
    ¬ Sat a C := by
  rintro ⟨l,p,u⟩
  exact n ⟨l,Or.inl ⟨p,by rintro rfl; simp [t] at u⟩,u⟩

private theorem right {a C D i} (n : ¬ Sat a (resolve C D i)) (t : a i = true) :
    ¬ Sat a D := by
  rintro ⟨l,p,u⟩
  exact n ⟨l,Or.inr ⟨p,by rintro rfl; simp [t] at u⟩,u⟩

theorem Family.subadditive (s : Family v P Q) (q) : Subadditive (charge v P Q q) := by
  intro C D i
  have t := meet P (f := Touch v q C) (g := Touch v q D)
    (h := Touch v q (resolve C D i)) (by
      rintro B _ ⟨a,m,u,n⟩
      cases h : v a i
      · exact Or.inl ⟨a,m,u,left n h⟩
      · exact Or.inr ⟨a,m,u,right n h⟩)
  unfold charge
  by_cases all : Covered v q (resolve C D i) Q
  · rcases s.cross i with ⟨B,m,⟨a,x,k⟩,b,y,l⟩ | ⟨b,h⟩
    · have shared : ∃ B ∈ P, Touch v q C B ∧ Touch v q D B :=
        ⟨B,s.sub m,⟨a,x,(all B m a x).1,left (all B m a x).2 k⟩,
          b,y,(all B m b y).1,right (all B m b y).2 l⟩
      simp only [all,shared,↓reduceIte] at t ⊢
      omega
    · cases b
      · have : Covered v q C Q := fun B m a x =>
          ⟨(all B m a x).1,left (all B m a x).2 (h B m a x)⟩
        simp only [all,this,↓reduceIte]; omega
      · have : Covered v q D Q := fun B m a x =>
          ⟨(all B m a x).1,right (all B m a x).2 (h B m a x)⟩
        simp only [all,this,↓reduceIte]; omega
  · simp only [all,↓reduceIte]; omega

def anyPoint (_ : Nat) := True

private theorem mono (P : Blocks) {f g : Block → Prop} (h : ∀ B, f B → g B) :
    count P f ≤ count P g := by
  induction P with
  | nil => exact Nat.le_refl _
  | cons B P ih =>
    have := h B
    by_cases a : f B <;> by_cases b : g B <;> simp [count,a,b] at ih this ⊢ <;> omega

theorem Family.free {F G} (s : Family v P Q)
    (nonempty : ∀ B ∈ P, ∃ a, a ∈ B)
    (one : ∀ C ∈ F, count P (Touch v anyPoint C) ≤ 1)
    (none : ∀ C ∈ G, ∀ B ∈ P, ∀ a ∈ B, Sat (v a) C)
    (q : Nat → Prop) : FreeGates F G (charge v P Q q) := by
  have bound (C) : charge v P Q q C ≤ count P (Touch v anyPoint C) ∨
      2 ≤ count P (Touch v anyPoint C) := by
    unfold charge
    split
    · rename_i all
      right
      apply Nat.le_trans s.two
      apply s.nd.length_le_of_subset
      intro B m
      obtain ⟨a,x⟩ := nonempty B (s.sub m)
      exact List.mem_filter.mpr ⟨s.sub m,decide_eq_true ⟨a,x,trivial,(all B m a x).2⟩⟩
    left
    rw [Nat.add_zero]
    apply mono
    rintro B ⟨a,x,_,n⟩
    exact ⟨a,x,trivial,n⟩
  refine ⟨⟨fun C m => by have := one C m; have := bound C; omega,s.subadditive q⟩,?_⟩
  intro C c
  have h : count P (Touch v anyPoint C) = 0 := by
    unfold count
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro B m
    obtain ⟨x,y⟩ := List.mem_filter.mp m
    obtain ⟨a,z,_,n⟩ := of_decide_eq_true y
    exact n (none C c B x a z)
  have := bound C
  omega

def Outside (v : Nat → Assignment) (R : Clause) (a : Nat) := Sat (v a) R
def Cut (v : Nat → Assignment) (R : Clause) (P : Blocks) :=
  ∃ B ∈ P, Touch v anyPoint R B ∧ Touch v (Outside v R) empty B

theorem split_charge {R : Clause} (s : Family v P Q)
    (nonempty : ∀ B ∈ P, ∃ a, a ∈ B)
    (hit : Cut v R P ∨ Covered v anyPoint R Q ∨ Covered v (Outside v R) empty Q) :
    charge v P Q (Outside v R) R = 0 ∧
    P.length < charge v P Q anyPoint R + charge v P Q (Outside v R) empty := by
  constructor
  · have no : ¬ Covered v (Outside v R) R Q := by
      intro c
      obtain ⟨B,m⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (by decide) s.two)
      obtain ⟨a,x⟩ := nonempty B (s.sub m)
      exact (c B m a x).2 (c B m a x).1
    simp [charge,no,count,Touch,Outside]
  have base := meet P (h := fun _ => True) (f := Touch v anyPoint R)
    (g := Touch v (Outside v R) empty) (by
      intro B m _
      obtain ⟨a,x⟩ := nonempty B m
      by_cases good : Sat (v a) R
      · exact Or.inr ⟨a,x,good,by simp [Sat,empty]⟩
      · exact Or.inl ⟨a,x,trivial,good⟩)
  have u : count P (fun _ => True) = P.length := by simp [count]
  rw [u] at base
  unfold charge
  unfold Cut at hit
  rcases hit with h | h | h <;> simp only [h,↓reduceIte] at base ⊢ <;> omega

/-- One point of T agrees with some point in A or B at each coordinate.
A clause false throughout A and B is then false somewhere in T. -/
def Between (v : Nat → Assignment) (A B T : Block) :=
  ∃ a ∈ T, ∀ i, ∃ b ∈ A ++ B, v b i = v a i

theorem Between.touch {A B T R} (h : Between v A B T)
    (x : ∀ a ∈ A, ¬ Sat (v a) R) (y : ∀ b ∈ B, ¬ Sat (v b) R) :
    Touch v anyPoint R T := by
  obtain ⟨a,m,p⟩ := h
  refine ⟨a,m,trivial,?_⟩
  rintro ⟨l,c,t⟩
  obtain ⟨b,n,z⟩ := p l.1
  exact ((List.mem_append.mp n).elim (x b) (y b)) ⟨l,c,z.trans t⟩

/-- Two families suffice if no clause can separate both of them
without cutting through an individual block. -/
theorem families {F G Q A B} (s : Family v P Q) (t : Family v P [A,B])
    (link : ∀ X ∈ Q, Between v X A B ∧ Between v X B A)
    (nonempty : ∀ X ∈ P, ∃ a, a ∈ X)
    (one : ∀ C ∈ F, count P (Touch v anyPoint C) ≤ 1)
    (none : ∀ C ∈ G, ∀ X ∈ P, ∀ a ∈ X, Sat (v a) C)
    (R : Clause) :
    ∃ w j, FreeGates F G w ∧ FreeGates F G j ∧ j R = 0 ∧ P.length < w R + j empty := by
  suffices z : ∃ U, Family v P U ∧
      (Cut v R P ∨ Covered v anyPoint R U ∨ Covered v (Outside v R) empty U) by
    obtain ⟨U,u,a⟩ := z
    exact ⟨_,_,u.free nonempty one none anyPoint,u.free nonempty one none (Outside v R),
      split_charge u nonempty a⟩
  by_cases cut : Cut v R P
  · exact ⟨Q,s,Or.inl cut⟩
  have inside {X} (m : X ∈ P) (h : Touch v anyPoint R X) : ∀ a ∈ X, ¬ Sat (v a) R :=
    fun a x good => cut ⟨X,m,h,a,x,good,by simp [Sat,empty]⟩
  have outside {U} (miss : ¬ ∃ X ∈ U, Touch v anyPoint R X) :
      Covered v (Outside v R) empty U := by
    intro X m a x
    exact ⟨byContradiction fun n => miss ⟨X,m,a,x,trivial,n⟩,by simp [Sat,empty]⟩
  by_cases left : ∃ X ∈ Q, Touch v anyPoint R X
  · obtain ⟨X,m,h⟩ := left
    have x := inside (s.sub m) h
    have a := t.sub (List.mem_cons_self (a := A))
    have b := t.sub (List.mem_cons_of_mem _ (List.mem_cons_self (a := B)))
    refine ⟨[A,B],t,Or.inr ?_⟩
    by_cases right : ∃ Y ∈ [A,B], Touch v anyPoint R Y
    · have both : Touch v anyPoint R A ∧ Touch v anyPoint R B := by
        obtain ⟨Y,y,k⟩ := right
        simp at y
        rcases y with rfl | rfl
        · exact ⟨k,(link X m).1.touch x (inside a k)⟩
        · exact ⟨(link X m).2.touch x (inside b k),k⟩
      left
      intro Y y r p
      simp at y
      rcases y with rfl | rfl
      · exact ⟨trivial,inside a both.1 r p⟩
      · exact ⟨trivial,inside b both.2 r p⟩
    exact Or.inr (outside right)
  exact ⟨Q,s,Or.inr (Or.inr (outside left))⟩

end Beavers.Reuse
