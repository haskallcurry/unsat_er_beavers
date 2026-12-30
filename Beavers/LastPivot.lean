import Beavers.Distance

/-! Charge shared resolutions only for the last remaining coordinate.
If a pivot pays for two rows and the first still retains a second
coordinate, then the second row has to agree on that coordinate.
The overlap hypothesis rules this out. Each row therefore needs its
own resolutions until the last coordinate, where sharing is capped. -/
namespace Beavers.Distance
open Classical

variable {α : Type} {F G : CNF} {V : List α} {row : α → Assignment}
  {start : α → List Nat} {q : Nat}

/-- Capacities count rows with a given pivot, allowing different
initial coordinates on every row. -/
structure Overlap (F : CNF) (V : List α) (row : α → Assignment)
    (start : α → List Nat) (q : Nat) : Prop where
  pos : 0 < q
  nd : V.Nodup
  initial : ∀ a ∈ V, Common F (row a) (start a)
  separate : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → ∀ i ∈ start a, i ∈ start b →
    ∀ j ∈ start a, j ≠ i → row a j ≠ row b j
  capacity : ∀ i, ∀ A : List α, A.Nodup → A ⊆ V → (∀ a ∈ A, i ∈ start a) → A.length ≤ q

namespace Overlap

def due (q n : Nat) := (n-1)*q + min 1 n
private def bill (q : Nat) (L : α → List Nat) (V : List α) :=
  (V.map (fun a => due q (L a).length)).sum

private theorem each {L M : α → List Nat} {p : α → Bool} (k : Nat)
    (h : ∀ a ∈ V, p a = true → due q (L a).length ≤ due q (M a).length + k)
    (z : ∀ a ∈ V, p a = false → L a = M a) :
    bill q L V ≤ bill q M V + (V.filter p).length * k := by
  induction V with
  | nil => simp [bill]
  | cons a V ih =>
    have t := ih (fun x m => h x (List.mem_cons_of_mem _ m))
      (fun x m => z x (List.mem_cons_of_mem _ m))
    cases u : p a
    · simpa [bill,u,z a List.mem_cons_self u,Nat.add_assoc] using t
    have := h a List.mem_cons_self u
    simp only [bill,List.map_cons,List.sum_cons,List.filter_cons,u,↓reduceIte,
      List.length_cons,Nat.succ_mul] at t ⊢
    omega

private theorem lose_one (pos : 0 < q) (L : List Nat) (i : Nat) (m : i ∈ L) :
    due q L.length ≤ due q (L.erase i).length + q := by
  rw [List.length_erase_of_mem m]
  have := List.length_pos_of_mem m
  unfold due
  by_cases a : 2 ≤ L.length
  · have eq : (L.length-1) * q = (L.length-1-1)*q+q := by
      rw [← Nat.succ_mul]
      congr 1; omega
    omega
  rw [show L.length = 1 by omega]
  simp; exact pos

private def State (F G : CNF) (V : List α) (row u : α → Assignment)
    (start L : α → List Nat) :=
  ∀ a ∈ V, Common G (u a) (L a) ∧ L a ⊆ start a ∧ ∀ i, Uses F i → u a i = row a i

private theorem step (t : Overlap F V row start q) {u L}
    (h : State F G V row u start L) {C D} (c : C ∈ G) (d : D ∈ G) (i : Nat) :
    ∃ M, State F (resolve C D i :: G) V row u start M ∧ bill q L V ≤ bill q M V + q := by
  let R := resolve C D i
  let hit := fun a => decide (¬ Sat (u a) R ∧ i ∈ L a)
  let A := V.filter hit
  let M := fun a => if hit a then (L a).erase i else L a
  have sub : A ⊆ V := List.filter_sublist.subset
  have nd : A.Nodup := t.nd.sublist List.filter_sublist
  have yes {a} (p : a ∈ A) := of_decide_eq_true (List.mem_filter.mp p).2
  have pivot {a} (p : a ∈ A) : i ∈ start a := (h a (sub p)).2.1 (yes p).2
  have retained : State F (R :: G) V row u start M := by
    intro a v
    obtain ⟨g,b,e⟩ := h a v
    refine ⟨?_,?_,e⟩
    · by_cases s : Sat (u a) R
      · simpa [M,hit,s] using g.keep s
      have eq : M a = (L a).erase i := by
        by_cases m : i ∈ L a
        · simp [M,hit,s,m]
        simp [M,hit,s,m,List.erase_of_not_mem m]
      rw [eq]; exact g.lose c d i
    unfold M; split
    · exact List.Subset.trans List.erase_subset b
    exact b
  refine ⟨M,retained,?_⟩
  have off : ∀ a ∈ V, hit a = false → L a = M a := fun a _ v => by simp [M,v]
  have on {a} (v : hit a = true) : M a = (L a).erase i := by simp [M,v]
  by_cases few : A.length ≤ 1
  · have cost : A.length * q ≤ q := by simpa using Nat.mul_le_mul_right q few
    apply Nat.le_trans _ (Nat.add_le_add_left cost _)
    apply each _ _ off
    intro a _ v
    rw [on v]; exact lose_one t.pos _ _ (of_decide_eq_true v).2
  have tiny (a) (m : a ∈ A) : (L a).length ≤ 1 := by
    obtain ⟨b,w⟩ := List.exists_mem_of_length_pos (l := A.erase a) (by
      rw [List.length_erase_of_mem m]; omega)
    have r := List.mem_of_mem_erase w
    have ne : a ≠ b := by rintro rfl; exact nd.not_mem_erase w
    apply Nat.le_of_not_gt
    intro long
    obtain ⟨j,s⟩ := List.exists_mem_of_length_pos (l := (L a).erase i) (by
      rw [List.length_erase_of_mem (yes m).2]; omega)
    have neq : j ≠ i := by rintro rfl; exact (h a (sub m)).1.nd.not_mem_erase s
    have j0 := (h a (sub m)).2.1 (List.mem_of_mem_erase s)
    have l := (retained a (sub m)).1.all _ List.mem_cons_self (yes m).1 j
      (by rw [on (List.mem_filter.mp m).2]; exact s)
    have active := (t.initial a (sub m)).active j j0
    have eq : u b j = row b j := (h b (sub r)).2.2 _ active
    have d := t.separate a (sub m) b (sub r) ne i (pivot m) (pivot r) j j0 neq
    apply (yes r).1
    exact ⟨_,l,by rw [eq,(h a (sub m)).2.2 _ active]; exact Bool.eq_not_of_ne (Ne.symm d)⟩
  have cost : A.length * 1 ≤ q := by
    rw [Nat.mul_one]; exact t.capacity i A nd sub (fun _ m => pivot m)
  apply Nat.le_trans _ (Nat.add_le_add_left cost _)
  apply each _ _ off
  intro a v z
  have len := tiny a (List.mem_filter.mpr ⟨v,z⟩)
  unfold due
  rw [show (L a).length-1 = 0 by omega,Nat.zero_mul]; omega

private theorem uniform {k} (L : α → List Nat) (len : ∀ a ∈ V, (L a).length = k) :
    bill q L V = V.length * due q k := by
  induction V with
  | nil => simp [bill]
  | cons a V ih =>
    have t := ih (fun x m => len x (List.mem_cons_of_mem _ m))
    simp only [bill,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,
      len a List.mem_cons_self] at t ⊢
    omega

/-- Distinct resolutions for the first k−1 coordinates per row and
one resolution per q rows for the final coordinate. -/
theorem resolutions (t : Overlap F V row start q) {k} (len : ∀ a ∈ V, (start a).length = k)
    {r e} (d : Derive F G r e) (out : empty ∈ G) :
    V.length * due q k ≤ r * q := by
  have aux : ∃ u L, State F G V row u start L ∧ bill q start V ≤ bill q L V + r*q := by
    clear out
    induction d with
    | start => exact ⟨row,start,fun a p => ⟨t.initial a p,List.Subset.refl _,fun _ _ => rfl⟩,
        by simp⟩
    | res _ c a _ _ ih =>
      obtain ⟨u,L,h,b⟩ := ih
      obtain ⟨M,j,f⟩ := t.step h c a _
      refine ⟨u,M,j,?_⟩
      rw [Nat.succ_mul]; omega
    | ext x y z prior f p w ih =>
      obtain ⟨u,L,h,b⟩ := ih
      refine ⟨fun a => setVar (u a) z (litVal (u a) x || litVal (u a) y),L,?_,b⟩
      intro a m
      obtain ⟨g,l,v⟩ := h a m
      refine ⟨g.gate f p w,l,?_⟩
      intro i s
      have ne : i ≠ z := by
        rintro rfl
        obtain ⟨C,c,d,t⟩ := s
        exact f ⟨_,prior.subset c,d,t⟩
      simp [setVar,ne,v i s]
  obtain ⟨u,L,h,b⟩ := aux
  have zero (a) (m : a ∈ V) : (L a).length = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro p
    obtain ⟨i,r⟩ := List.exists_mem_of_length_pos p
    exact (h a m).1.all _ out (by simp [empty,Sat]) i r
  rw [uniform start len,uniform L zero,show due q 0 = 0 by simp [due],Nat.mul_zero,Nat.zero_add] at b
  exact b

end Overlap
end Beavers.Distance
