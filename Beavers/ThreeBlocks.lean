import Beavers.BlockWeight
import Beavers.TwoMerges

/-! Three linked families of private assignments obstruct two merges.
A shared clause that cuts a block charges it twice. If no block is cut,
each shared clause can touch at most one surviving family without
earning a bonus. The final empty clause covers the remaining family. -/
namespace Beavers.Reuse
open Classical

def Linked (v : Nat → Assignment) (X Y : Blocks) :=
  ∀ A ∈ X, ∀ B ∈ Y, ∀ D ∈ Y, Between v A B D

private def Inside (q : Nat → Prop) (X : Blocks) :=
  ∀ B ∈ X, ∀ a ∈ B, q a

private def rest (v : Nat → Assignment) (q : Nat → Prop) (R : Clause) (a : Nat) :=
  q a ∧ Sat (v a) R

private abbrev cutAt (v : Nat → Assignment) (P : Blocks) (q : Nat → Prop) (R : Clause) :=
  ∃ B ∈ P, Touch v q R B ∧ Touch v (rest v q R) empty B

variable {v : Nat → Assignment} {P Q X Y Z : Blocks} {q : Nat → Prop} {R : Clause}

private theorem survive (s : Family v P X) (t : Family v P Y) (link : Linked v X Y)
    (x : Inside q X) (y : Inside q Y) (whole : ¬ cutAt v P q R)
    (no : ¬ Covered v q R Y) :
    Inside (rest v q R) X ∨ Inside (rest v q R) Y := by
  have full {U} (m : Inside q U) (n : ¬ ∃ B ∈ U, Touch v anyPoint R B) :
      Inside (rest v q R) U := fun B b a h =>
    ⟨m B b a h,byContradiction fun z => n ⟨B,b,a,h,trivial,z⟩⟩
  have all {U B} (u : Family v P U) (m : Inside q U) (b : B ∈ U)
      (k : Touch v anyPoint R B) : ∀ a ∈ B, ¬ Sat (v a) R := by
    obtain ⟨c,l,_,r⟩ := k
    exact fun a h g => whole ⟨B,u.sub b,⟨c,l,m B b c l,r⟩,
      a,h,⟨m B b a h,g⟩,by simp [Sat,empty]⟩
  by_cases a : ∃ A ∈ X, Touch v anyPoint R A
  · by_cases b : ∃ B ∈ Y, Touch v anyPoint R B
    · obtain ⟨A,i,p⟩ := a
      obtain ⟨B,j,r⟩ := b
      exfalso
      apply no
      intro D k c l
      have h := (link A i B j D k).touch (all s x i p) (all t y j r)
      exact ⟨y D k c l,all t y k h c l⟩
    exact .inr (full y b)
  exact .inl (full x a)

private theorem bill (v P q R) :
    count P (Touch v q empty) + (if cutAt v P q R then 1 else 0) ≤
      count P (Touch v q R) + count P (Touch v (rest v q R) empty) := by
  unfold cutAt
  apply meet
  rintro B _ ⟨a,h,p,r⟩
  by_cases b : Sat (v a) R
  · exact .inr ⟨a,h,⟨p,b⟩,r⟩
  exact .inl ⟨a,h,p,b⟩

private theorem free_of_sat (s : Family v P Q) (nonempty : ∀ B ∈ P, ∃ a, a ∈ B)
    (h : ∀ a, q a → Sat (v a) R) : charge v P Q q R = 0 := by
  have no : ¬ Covered v q R Q := by
    intro c
    obtain ⟨B,m⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (by decide) s.two)
    obtain ⟨a,x⟩ := nonempty B (s.sub m)
    exact (c B m a x).2 (h a (c B m a x).1)
  have miss (B) : ¬ Touch v q R B := by
    rintro ⟨a,_,u,n⟩
    exact n (h a u)
  simp [charge,no,count,miss]

theorem three_families {F G} (s : Family v P X) (t : Family v P Y) (u : Family v P Z)
    (xy : Linked v X Y) (xz : Linked v X Z) (yz : Linked v Y Z)
    (nonempty : ∀ B ∈ P, ∃ a, a ∈ B) (len : P.length = F.length)
    (one : ∀ C ∈ F, count P (Touch v anyPoint C) ≤ 1)
    (none : ∀ C ∈ G, ∀ B ∈ P, ∀ a ∈ B, Sat (v a) C) :
    ThreeWeights F G := by
  intro R T
  let q := rest v anyPoint R
  let r := rest v q T
  suffices better : ∃ Q, Family v P Q ∧
      P.length < charge v P Q anyPoint R + charge v P Q q T + charge v P Q r empty by
    obtain ⟨Q,h,large⟩ := better
    rw [len] at large
    exact ⟨_,_,_,h.free nonempty one none anyPoint,h.free nonempty one none q,
      h.free nonempty one none r,free_of_sat h nonempty (fun _ a => a.2),
      free_of_sat h nonempty (fun _ a => a.1.2),free_of_sat h nonempty (fun _ a => a.2),large⟩
  apply byContradiction
  intro notBetter
  have base : count P (Touch v anyPoint empty) = P.length := by
    unfold count
    rw [List.filter_eq_self.mpr]
    intro B m
    obtain ⟨a,h⟩ := nonempty B m
    exact decide_eq_true ⟨a,h,trivial,by simp [Sat,empty]⟩
  have left := bill v P anyPoint R
  rw [base] at left
  have right := bill v P q T
  have tight {Q} (a : Family v P Q) :
      ¬ cutAt v P anyPoint R ∧ ¬ cutAt v P q T ∧ ¬ Covered v anyPoint R Q ∧
      ¬ Covered v q T Q ∧ ¬ Inside r Q := by
    have le := Nat.le_of_not_gt (fun b => notBetter ⟨Q,a,b⟩)
    unfold charge at le
    suffices h : ¬ cutAt v P anyPoint R ∧ ¬ cutAt v P q T ∧ ¬ Covered v anyPoint R Q ∧
        ¬ Covered v q T Q ∧ ¬ Covered v r empty Q from
      ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun k =>
        h.2.2.2.2 fun B b c d => ⟨k B b c d,by simp [Sat,empty]⟩⟩
    have z : (if cutAt v P anyPoint R then 1 else 0) = 0 ∧
        (if cutAt v P q T then 1 else 0) = 0 ∧ (if Covered v anyPoint R Q then 1 else 0) = 0 ∧
        (if Covered v q T Q then 1 else 0) = 0 ∧ (if Covered v r empty Q then 1 else 0) = 0 := by
      dsimp only [r,q] at le right ⊢
      omega
    simpa using z
  have noR := (tight s).1
  have noT := (tight s).2.1
  have pair {A B} (a : Family v P A) (b : Family v P B) (l : Linked v A B) :
      Inside q A ∨ Inside q B :=
    survive a b l (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) noR (tight b).2.2.1
  have finish {A B} (a : Family v P A) (b : Family v P B) (l : Linked v A B)
      (i : Inside q A) (j : Inside q B) : False :=
    (survive a b l i j noT (tight b).2.2.2.1).elim (tight a).2.2.2.2 (tight b).2.2.2.2
  rcases pair s t xy with a | b
  · exact (pair t u yz).elim (finish s t xy a) (finish s u xz a)
  exact (pair s u xz).elim (fun a => finish s t xy a b) (finish t u yz b)

end Beavers.Reuse
