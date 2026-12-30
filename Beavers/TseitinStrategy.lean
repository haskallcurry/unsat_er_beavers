import Beavers.TseitinCNF
import Beavers.StrategyEncoding

/-! Querying a parity accumulator can be answered by querying all incident
edge values at its vertex. The local strategy spends at most the degree
cap per query in the width-three encoding. -/
namespace Beavers.Tseitin
open Classical
noncomputable section

variable {E : Graph} {n i a b s x y z : Nat} {S V T : List Nat} {v w : Assignment}

private def deps (E : Graph) (i : Nat) :=
  if i < E.length then [i] else star E ((i-E.length)/(cap+1))

private def evaluate (E : Graph) (v : Assignment) : Assignment := fun i =>
  if i < E.length then v i else
    let L := deps E i
    parity v (L.drop (L.length - (i-E.length) % (cap+1)))

private theorem small (deg : ∀ a, (star E a).length ≤ cap) (i : Nat) : (deps E i).length ≤ cap := by
  unfold deps
  split
  · exact show 1 ≤ cap by decide
  exact deg _

private theorem fixed (E : Graph) (i : Nat) (v w : Assignment) (g : Agrees (deps E i) v w) :
    evaluate E v i = evaluate E w i := by
  by_cases p : i < E.length
  · simpa [evaluate,p] using g i (by simp [deps,p])
  simp only [evaluate,p,↓reduceIte]
  apply parity_congr
  exact fun _ m => g _ ((List.drop_sublist _ _).subset m)

private theorem deps_wire (h : i ≤ cap) : deps E (wire E a i) = star E a := by
  simp [deps,wire,Nat.mul_add_div (Nat.succ_pos cap),Nat.div_eq_of_lt (by omega : i < cap+1)]
  omega

private theorem eval_wire (deg : ∀ a, (star E a).length ≤ cap) (u : S.IsSuffix (star E a)) :
    evaluate E v (wire E a S.length) = parity v S := by
  have t := Nat.le_trans u.length_le (deg a)
  have miss : ¬ wire E a S.length < E.length := by unfold wire; omega
  simp only [evaluate,miss,↓reduceIte,deps_wire t]
  have eq : (wire E a S.length - E.length) % (cap+1) = S.length := by
    simp [wire,Nat.mod_eq_of_lt (by omega : S.length < cap+1)]
  rw [eq]
  obtain ⟨L,h⟩ := u
  rw [← h,List.length_append,Nat.add_sub_cancel,List.drop_left]

private theorem eval_chain (deg : ∀ a, (star E a).length ≤ cap) (u : S.IsSuffix (star E a)) :
    Models (evaluate E v) (chain E a S) := by
  induction S with
  | nil =>
    intro C c
    simp [chain] at c
    subst C
    exact unit_iff.mpr (eval_wire deg u)
  | cons i S ih =>
    have t := (List.suffix_cons i S).trans u
    intro C c
    rw [chain] at c
    rcases List.mem_append.mp c with m | m
    · have h : evaluate E v i = v i := by
        have z : i < E.length := index_bound (u.subset List.mem_cons_self)
        simp [evaluate,z]
      apply xor_iff.mpr _ C m
      exact (eval_wire deg u).trans (by rw [parity,h,eval_wire deg t])
    exact ih t _ m

/-- The vertex strategy also answers queries on the variables of the CNF. -/
def cnfStrategy (p : 0 < s) (span : Spans (3*s) E) (exp : Expands s E)
    (deg : ∀ a, (star E a).length ≤ cap) (h : b * cap ≤ s) :
    LocalStrategy (formula s E) b := by
  apply (strategy p span exp).encode (deps E) (evaluate E) (small deg) h (fixed E)
  intro S v g C c sub
  obtain ⟨a,t,m⟩ := List.mem_flatMap.mp c
  rcases List.mem_cons.mp m with rfl | m
  · have u : wire E a (star E a).length ∈ S := sub (wire E a (star E a).length,charge a) (by simp [last,clause])
    have all : star E a ⊆ S.flatMap (deps E) := by
      intro i q
      exact List.mem_flatMap.mpr ⟨_,u,by rw [deps_wire (deg a)]; exact q⟩
    exact unit_iff.mpr ((eval_wire deg List.suffix_rfl).trans
      (Good.local_eq g p (List.mem_range.mp t) all))
  exact eval_chain deg List.suffix_rfl C m

end
end Beavers.Tseitin
