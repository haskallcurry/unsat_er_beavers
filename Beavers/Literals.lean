import Beavers.Core

/-! Literal occurrences in the input, counting each sign separately.
A literal repeated in different clauses contributes once per clause.
Within a clause it occurs at most once by the set representation. -/
namespace Beavers
open Classical

private def signs (n : Nat) : List Lit :=
  (List.range n).map (fun i => (i,false)) ++ (List.range n).map (fun i => (i,true))

noncomputable def literalWidth (n : Nat) (C : Clause) :=
  ((signs n).filter (fun l => decide (C l))).length

noncomputable def literalCount (n : Nat) (F : CNF) :=
  (F.map (literalWidth n)).sum

private theorem all_literals (n : Nat) : (signs n).Nodup := by
  refine List.nodup_append.mpr ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
  · exact List.Pairwise.imp (fun ne eq => ne (Prod.mk.inj eq).1) List.nodup_range
  · exact List.Pairwise.imp (fun ne eq => ne (Prod.mk.inj eq).1) List.nodup_range
  simp

theorem literalWidth_ge {n} {C : Clause} {L : List Lit} (nd : L.Nodup) (bound : ∀ l ∈ L, l.1 < n)
    (sub : ∀ l ∈ L, C l) : L.length ≤ literalWidth n C := by
  unfold literalWidth
  apply nd.length_le_of_subset
  rintro ⟨i,b⟩ m
  have t := bound _ m
  refine List.mem_filter.mpr ⟨?_,decide_eq_true (sub _ m)⟩
  cases b <;> simp [signs] at t ⊢ <;> assumption

theorem literalWidth_eq {n} {C : Clause} {L : List Lit} (nd : L.Nodup) (bound : ∀ l ∈ L, l.1 < n)
    (all : ∀ l, C l ↔ l ∈ L) : literalWidth n C = L.length := by
  refine Nat.le_antisymm ?_ (literalWidth_ge nd bound (fun l m => (all l).mpr m))
  apply ((all_literals n).sublist List.filter_sublist).length_le_of_subset
  intro l m
  exact (all l).mp (of_decide_eq_true (List.mem_filter.mp m).2)

theorem literalCount_append (n F G) :
    literalCount n (F ++ G) = literalCount n F + literalCount n G := by
  simp [literalCount]

theorem literalCount_map {α} {n : Nat} {f : α → Clause} {S : List α} {w}
    (h : ∀ a ∈ S, literalWidth n (f a) = w) :
    literalCount n (S.map f) = S.length * w := by
  induction S with
  | nil => simp [literalCount]
  | cons a S ih =>
    have t := ih (fun x m => h x (List.mem_cons_of_mem _ m))
    change literalWidth n (f a) + literalCount n (S.map f) = _
    rw [t,h a List.mem_cons_self,List.length_cons,Nat.succ_mul,Nat.add_comm]

end Beavers
