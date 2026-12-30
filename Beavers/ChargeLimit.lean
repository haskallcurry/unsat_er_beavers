import Beavers.CoordinateCost
import Beavers.Literals
import Beavers.Number

/-! Limits of the two lower bounds from common coordinates. A bound on
the value of a certificate says nothing about the existence of short
refutations. The argument works even with repeated or correlated rows. -/
namespace Beavers
open Classical

variable {F : CNF} {n m : Nat} {C : Clause}

private theorem Eligible.width_pos (e : Eligible n m F) (p : 0 < n) (c : C ∈ F) :
    0 < literalWidth n C := by
  obtain ⟨D,d,b,h⟩ := e.active 0 p
  have someLit : ∃ l, C l := by
    by_cases same : C = D
    · exact ⟨(0,b),same.symm ▸ h⟩
    obtain ⟨v,a⟩ := e.essential _ d
    obtain ⟨l,u,_⟩ := a _ c same
    exact ⟨l,u⟩
  obtain ⟨⟨i,s⟩,l⟩ := someLit
  have t := e.bound i ⟨C,c,s,l⟩
  exact literalWidth_ge (L := [(i,s)]) (by simp) (by simpa) (by simpa)

namespace Distance

private theorem missed (u : Unsat F) (v : Assignment) : ∃ C ∈ F, ¬ Sat v C := by
  exact byContradiction fun no => u v fun C c => byContradiction fun h => no ⟨C,c,h⟩

private theorem Common.width {v L} (a : Common F v L) (b : Bounded F n) (c : C ∈ F)
    (miss : ¬ Sat v C) : L.length ≤ literalWidth n C := by
  let T := L.map fun i => (i,!(v i))
  have eq : T.length = L.length := List.length_map _
  rw [← eq]
  apply literalWidth_ge
  · exact List.pairwise_map.mpr (a.nd.imp (fun ne t => ne (Prod.mk.inj t).1))
  · intro l m
    obtain ⟨i,r,rfl⟩ := List.mem_map.mp m
    exact b _ (a.active _ r)
  intro l m
  obtain ⟨i,r,rfl⟩ := List.mem_map.mp m
  exact a.all C c miss i r

/-- After the first row, a positive charge uses at most the width
of a newly missed input clause minus one. -/
private noncomputable def used (n : Nat) (V : List Assignment) (C : Clause) : Nat :=
  if ∀ w ∈ V, Sat w C then 0 else literalWidth n C - 1

private theorem used_mono (n V v C) : used n V C ≤ used n (v :: V) C := by
  simp only [used,List.forall_mem_cons]
  split <;> split <;> first | omega | grind

private theorem used_sum {V v C} (c : C ∈ F) :
    (F.map (used n V)).sum + used n (v :: V) C ≤
    (F.map (used n (v :: V))).sum + used n V C := by
  have mono (G : CNF) : (G.map (used n V)).sum ≤ (G.map (used n (v :: V))).sum := by
    induction G with
    | nil => exact Nat.le_refl _
    | cons D G ih => exact Nat.add_le_add (used_mono _ _ _ D) ih
  induction F with
  | nil => contradiction
  | cons D F ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp c with rfl | m
    · have := mono F; omega
    have := used_mono n V v D
    have := ih m
    omega

private theorem Count.spent {V k} (h : Count F V k) (e : Eligible n m F) :
    k ≤ (F.map (used n V)).sum + (if V = [] then 0 else 1) := by
  induction h with
  | nil => exact Nat.zero_le _
  | @cons V k v j prev a ih =>
    obtain ⟨C,c,f⟩ := missed e.unsat v
    have inc := used_sum (n := n) (V := V) (v := v) c
    have le := used_mono n V v C
    simp only [List.cons_ne_nil,↓reduceIte]
    rcases a with rfl | ⟨⟨L,h,t⟩,s⟩
    · split at ih <;> omega
    have fresh : ∀ w ∈ V, Sat w C := by
      intro w u
      obtain ⟨I,h,p,d⟩ := s w u
      obtain ⟨i,q⟩ := List.exists_mem_of_length_pos (by omega : 0 < I.length)
      exact ⟨_,h.all C c f i q,Bool.eq_not_of_ne (d i q).symm⟩
    rw [show used n V C = 0 from ite_eq_left fresh,
      show used n (v :: V) C = literalWidth n C - 1 by simp [used,f]] at inc
    have t' := h.width e.bound c f
    cases V with
    | nil =>
      cases prev
      simp only [Nat.zero_add]
      omega
    | cons w W =>
      obtain ⟨I,r,p,_⟩ := s w List.mem_cons_self
      have := r.width e.bound c f
      simp only [List.cons_ne_nil,↓reduceIte] at ih
      omega

/-- Even the best ordering of assignments in the distance method
cannot certify more than the input literal count minus m−1. -/
theorem Count.ceiling {V k} (h : Count F V k) (e : Eligible n m F) :
    k + m ≤ literalCount n F + 1 := by
  have aux (G : CNF) (sub : G ⊆ F) (p : 0 < n) :
      (G.map (used n V)).sum + G.length ≤ literalCount n G := by
    induction G with
    | nil => exact Nat.le_refl _
    | cons D G ih =>
      obtain ⟨d,r⟩ := List.cons_subset.mp sub
      have := e.width_pos p d
      have b := ih r
      change used n V D + (G.map (used n V)).sum + (G.length + 1) ≤
        literalWidth n D + literalCount n G
      have hD : used n V D < literalWidth n D := by unfold used; split <;> omega
      omega
  by_cases p : 0 < n
  · have := aux F (List.Subset.refl _) p
    have := h.spent e
    rw [← e.size]
    split at this <;> omega
  have q := e.feasible
  have z : n = 0 := by omega
  simp [feasible,z] at q
  have h0 := h.lower (complete e.bound e.unsat)
  rw [z] at h0
  simp at h0
  omega

namespace Tariff
variable {N k : Nat} {row : Nat → Assignment} {price : Nat → Nat}

private theorem split_length (p : Nat → Bool) (A : List Nat) :
    A.length = (A.filter p).length + (A.filter fun a => !(p a)).length := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    cases h : p a <;> simp [h] <;> omega

/-- All rows missing a fixed input agree on the tracked coordinates.
A cover by b such inputs bounds the price of any individual decrease
by b, even if a row is sampled many times. -/
private theorem cover (t : Tariff F N k row price) {s} (le : s < k)
    (G : CNF) (sub : G ⊆ F) (A : List Nat) (nd : A.Nodup) (lt : ∀ a ∈ A, a < N)
    (all : ∀ a ∈ A, ∃ C ∈ G, ¬ Sat (row a) C) :
    price (s+1) * A.length ≤ G.length * N := by
  induction G generalizing A with
  | nil =>
    have : A = [] := by
      cases A with
      | nil => rfl
      | cons a A => obtain ⟨_,h,_⟩ := all a List.mem_cons_self; contradiction
    simp [this]
  | cons C G ih =>
    obtain ⟨c,sub⟩ := List.cons_subset.mp sub
    let p := fun a => decide (¬ Sat (row a) C)
    let B := A.filter p
    have low {a} (h : a ∈ B) := lt _ (List.mem_filter.mp h).1
    have fail {a} (h : a ∈ B) : ¬ Sat (row a) C :=
      of_decide_eq_true (List.mem_filter.mp h).2
    have small {i} (m : i ∈ List.range s) := Nat.lt_trans (List.mem_range.mp m) le
    have cap := t.rectangle B (List.range s) (nd.sublist List.filter_sublist)
      List.nodup_range (fun _ m => low m) (fun _ m => small m) (by
        intro a u b v i r
        have h := (t.initial a (low u)).all C c (fail u) i (List.mem_range.mpr (small r))
        exact byContradiction fun ne => fail v ⟨_,h,Bool.eq_not_of_ne (Ne.symm ne)⟩)
    rw [List.length_range] at cap
    let D := A.filter fun a => !(p a)
    have rest := ih sub D (nd.sublist List.filter_sublist) (fun _ m => lt _ (List.mem_filter.mp m).1)
      (by
        intro a m
        obtain ⟨u,v⟩ := List.mem_filter.mp m
        obtain ⟨E,i,no⟩ := all a u
        exact ⟨E,(List.mem_cons.mp i).resolve_left (by rintro rfl; simp [p,no] at v),no⟩)
    rw [split_length p A,Nat.mul_add,List.length_cons,Nat.succ_mul,Nat.add_comm _ N]
    exact Nat.add_le_add cap rest

/-- Count only clauses wide enough to supply the initial coordinates. -/
noncomputable def wide (n k : Nat) (F : CNF) :=
  F.filter (fun C => decide (k ≤ literalWidth n C))

theorem price_le (t : Tariff F N k row price) (e : Eligible n m F) {s} (le : s < k) :
    price (s+1) ≤ (wide n k F).length := by
  apply Nat.le_of_mul_le_mul_right _ t.pos
  have b := t.cover le (wide n k F) (fun _ m => (List.mem_filter.mp m).1) (List.range N)
    List.nodup_range (fun _ l => List.mem_range.mp l) (by
      intro a u
      obtain ⟨C,c,f⟩ := missed e.unsat (row a)
      have bound := (t.initial a (List.mem_range.mp u)).width e.bound c f
      rw [List.length_range] at bound
      exact ⟨C,List.mem_filter.mpr ⟨c,decide_eq_true bound⟩,f⟩)
  rwa [List.length_range] at b

theorem wide_ceiling (t : Tariff F N k row price) (e : Eligible n m F) :
    credit price k ≤ 1 + (k-1) * (wide n k F).length := by
  have unit : price 1 ≤ 1 := by
    have q := t.rectangle (List.range N) [] List.nodup_range (by simp)
      (fun _ l => List.mem_range.mp l) (by simp) (by simp)
    simp only [List.length_nil,List.length_range] at q
    exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.one_mul] using q) t.pos
  have aux (s : Nat) (le : s ≤ k) :
      credit price s ≤ 1 + (s-1) * (wide n k F).length := by
    induction s with
    | zero => simp [credit]
    | succ s ih =>
      cases s with
      | zero => simpa [credit] using unit
      | succ s =>
        have a := ih (by omega)
        have b := t.price_le e (show s+1 < k by omega)
        rw [credit,Nat.add_sub_cancel,Nat.succ_mul]
        rw [Nat.add_sub_cancel] at a
        omega
  exact aux k (Nat.le_refl _)

/-- Like ordered distance certificates, the rectangle method always
leaves at least m−1 input literal occurrences uncharged. -/
theorem ceiling (t : Tariff F N k row price) (e : Eligible n m F) :
    credit price k + m ≤ literalCount n F + 1 := by
  by_cases p : 0 < n
  · have aux (G : CNF) (sub : G ⊆ F) :
        (k-1) * (wide n k G).length + G.length ≤ literalCount n G := by
      induction G with
      | nil => simp [wide,literalCount]
      | cons D G ih =>
        obtain ⟨d,r⟩ := List.cons_subset.mp sub
        have := e.width_pos p d
        have b := ih r
        change (k-1) * (wide n k (D :: G)).length + (G.length + 1) ≤
          literalWidth n D + literalCount n G
        by_cases big : k ≤ literalWidth n D
        · rw [show wide n k (D :: G) = D :: wide n k G by simp [wide,big],
            List.length_cons,Nat.mul_succ]
          omega
        rw [show wide n k (D :: G) = wide n k G by simp [wide,big]]
        omega
    have := aux F (List.Subset.refl _)
    have := t.wide_ceiling e
    rw [← e.size]
    omega
  have q := e.feasible
  have z : n = 0 := by omega
  simp [feasible,z] at q
  have h0 := t.lower (complete e.bound e.unsat)
  rw [z] at h0
  simp at h0
  omega

end Tariff
end Distance
end Beavers
