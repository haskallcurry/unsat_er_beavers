import Beavers.Distance

/-! A charge that depends on how many coordinates are still common.
If a resolvent is false on a set of rows, all these rows agree on each
coordinate retained by any one of them. A bound on the size of such
a rectangle limits the total charge for one resolution to N. -/
namespace Beavers.Distance
open Classical

/-- Credit held by a row with s common coordinates. One step can remove
at most the last summand. All charges are scaled by the number of rows. -/
def credit (price : Nat → Nat) : Nat → Nat
  | 0 => 0
  | s+1 => credit price s + price (s+1)

/-- For each input row, keep n coordinates present in all its falsified
clauses. The rectangle bound concerns subsets of the original rows. -/
structure Tariff (F : CNF) (N n : Nat) (row : Nat → Assignment) (price : Nat → Nat) : Prop where
  pos : 0 < N
  initial : ∀ a < N, Common F (row a) (List.range n)
  rectangle : ∀ (A I : List Nat), A.Nodup → I.Nodup →
    (∀ a ∈ A, a < N) → (∀ i ∈ I, i < n) →
    (∀ a ∈ A, ∀ b ∈ A, ∀ i ∈ I, row a i = row b i) →
    price (I.length + 1) * A.length ≤ N

namespace Tariff

variable {F G : CNF} {N n : Nat} {row : Nat → Assignment} {price : Nat → Nat}

private def total (price : Nat → Nat) (L : Nat → List Nat) (A : List Nat) :=
  (A.map (fun a => credit price (L a).length)).sum

private theorem start (A : List Nat) :
    total price (fun _ => List.range n) A = credit price n * A.length := by
  induction A with
  | nil => simp [total]
  | cons a A ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_range,List.length_cons,Nat.mul_succ] at *
    omega

private theorem charge {L M : Nat → List Nat} (hit : Nat → Bool) (bound : Nat)
    (A : List Nat) (yes : ∀ a ∈ A, hit a = true →
      credit price (L a).length ≤ credit price (M a).length + bound)
    (no : ∀ a ∈ A, hit a = false → L a = M a) :
    total price L A ≤ total price M A + bound * (A.filter hit).length := by
  induction A with
  | nil => simp [total]
  | cons a A ih =>
    have t := ih (fun _ m => yes _ (List.mem_cons_of_mem _ m))
      (fun _ m => no _ (List.mem_cons_of_mem _ m))
    cases h : hit a
    · have e := no a List.mem_cons_self h
      simpa [total,h,e,Nat.add_assoc] using t
    have t' := yes a List.mem_cons_self h
    simp only [total,List.map_cons,List.sum_cons,List.filter_cons,h,↓reduceIte,
      List.length_cons,Nat.mul_succ] at t ⊢
    omega

private def Retained (G : CNF) (N n : Nat) (row u : Nat → Assignment) (L : Nat → List Nat) :=
  ∀ a < N, Common G (u a) (L a) ∧ (∀ i ∈ L a, i < n) ∧ ∀ i < n, u a i = row a i

private theorem step (t : Tariff F N n row price)
    {u L} (h : Retained G N n row u L) {C D} (c : C ∈ G) (d : D ∈ G) (i : Nat) :
    ∃ M, Retained (resolve C D i :: G) N n row u M ∧
      total price L (List.range N) ≤ total price M (List.range N) + N := by
  let R := resolve C D i
  let hit := fun a => decide (¬ Sat (u a) R)
  let A := (List.range N).filter hit
  let M := fun a => if hit a then (L a).erase i else L a
  have inside {a} (m : a ∈ A) := List.mem_range.mp (List.mem_filter.mp m).1
  have miss {a} (m : a ∈ A) : ¬ Sat (u a) R := of_decide_eq_true (List.mem_filter.mp m).2
  have retained : Retained (R :: G) N n row u M := by
    intro a b
    obtain ⟨p,q,e⟩ := h a b
    by_cases v : Sat (u a) R
    · simp only [M,hit,v,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte]
      exact ⟨p.keep v,q,e⟩
    simp only [M,hit,decide_eq_true v,↓reduceIte]
    exact ⟨p.lose c d i,(fun j m => q j (List.mem_of_mem_erase m)),e⟩
  refine ⟨M,retained,Nat.le_trans (charge hit (N / A.length) _ ?_ ?_)
    (Nat.add_le_add_left (Nat.div_mul_le_self N A.length) _)⟩
  · intro a m ha
    have mem : a ∈ A := List.mem_filter.mpr ⟨m,ha⟩
    obtain ⟨p,q,_⟩ := retained a (inside mem)
    have same {j} (w : j ∈ M a) (b) (r : b ∈ A) : row b j = u a j := by
      have lit := p.all R List.mem_cons_self (miss mem) j w
      have ne : u b j ≠ !(u a j) := fun eq => miss r ⟨_,lit,eq⟩
      rw [← (h b (inside r)).2.2 j (q _ w)]
      cases v : u a j <;> cases w : u b j <;> simp_all only [Bool.not_true,Bool.not_false] <;> contradiction
    have le := t.rectangle A (M a) (List.nodup_range.sublist List.filter_sublist)
      p.nd (fun _ r => inside r) q
      (fun _ r _ s _ w => (same w _ r).trans (same w _ s).symm)
    have b := (Nat.le_div_iff_mul_le (List.length_pos_of_mem mem)).mpr le
    have e : (M a).length = (L a).length ∨ (L a).length = (M a).length+1 := by
      simp only [M,ha,↓reduceIte,List.length_erase]; split <;> omega
    rcases e with e | e
    · rw [e]; omega
    rw [e,credit]; omega
  · intro a _ ha; simp [M,ha]

private theorem done {u L} (h : Retained G N n row u L) (e : empty ∈ G) :
    total price L (List.range N) = 0 := by
  have aux (A : List Nat) (sub : A ⊆ List.range N) : total price L A = 0 := by
    induction A with
    | nil => simp [total]
    | cons a A ih =>
      obtain ⟨m,s⟩ := List.cons_subset.mp sub
      have z : L a = [] := by
        cases eq : L a with
        | nil => rfl
        | cons i l => exact False.elim ((h a (List.mem_range.mp m)).1.all _ e
            (by simp [Sat,empty]) i (by simp [eq]))
      simpa [total,z,credit] using ih s
  exact aux _ (List.Subset.refl _)

/-- The bound counts only resolutions, even if introductions are free. -/
theorem resolutions (t : Tariff F N n row price)
    {r e} (d : Derive F G r e) (out : empty ∈ G) : credit price n ≤ r := by
  have aux : ∃ u L, Retained G N n row u L ∧
      credit price n * N ≤ total price L (List.range N) + r * N := by
    clear out
    induction d with
    | start =>
      exact ⟨row,fun _ => List.range n,
        fun a b => ⟨t.initial a b,fun _ m => List.mem_range.mp m,fun _ _ => rfl⟩,
        by simp only [start,List.length_range,Nat.zero_mul,Nat.add_zero,Nat.le_refl]⟩
    | res _ c d _ _ ih =>
      obtain ⟨u,L,h,b⟩ := ih
      obtain ⟨M,q,a⟩ := t.step h c d _
      refine ⟨u,M,q,?_⟩
      rw [Nat.succ_mul]; omega
    | ext x y z prior f p q ih =>
      obtain ⟨u,L,h,b⟩ := ih
      refine ⟨fun a => setVar (u a) z (litVal (u a) x || litVal (u a) y),L,?_,b⟩
      intro a m
      obtain ⟨j,l,w⟩ := h a m
      refine ⟨j.gate f p q,l,?_⟩
      intro i v
      obtain ⟨C,c,r⟩ := (t.initial a m).active i (List.mem_range.mpr v)
      have ne : i ≠ z := by rintro rfl; exact f ⟨C,prior.subset c,r⟩
      simp [setVar,ne,w _ v]
  obtain ⟨u,L,h,b⟩ := aux
  rw [done h out,Nat.zero_add] at b
  exact Nat.le_of_mul_le_mul_right b t.pos

theorem lower (t : Tariff F N n row price) {j} (p : Refutes F j) :
    credit price n ≤ j := by
  obtain ⟨_,_,_,d,a,b⟩ := p
  have := t.resolutions d a
  omega

end Tariff
end Beavers.Distance
