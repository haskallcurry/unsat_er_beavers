import Beavers.TseitinGraph
import Beavers.ProjectionWords

/-! On 3s vertices, consider cuts with both sides of size at least s.
As long as at most 163s edges have been used, fewer than s/4 vertices
can be at the degree cap. At least one out of every sixteen ordered
vertex pairs then crosses any given cut and has both endpoints free. -/
namespace Beavers.Tseitin
open Classical Averaging Projection
noncomputable section

variable {E : Graph} {n i a b s : Nat} {S V : List Nat} {e : Edge}

def cap : Nat := 1312
def Free (E : Graph) (a : Nat) := (star E a).length < cap
def Available (E : Graph) (e : Edge) := Free E e.1 ∧ Free E e.2
def Hit (E : Graph) (S : List Nat) (e : Edge) := crosses S e ∧ Available E e

theorem incidences (E : Graph) (V : List Nat) (nd : V.Nodup) :
    mass V (fun a => (star E a).length) ≤ 2*E.length := by
  induction E with
  | nil => simp [star,indices,const]
  | cons e E ih =>
    have u : (V.filter fun a => decide (touches a e)).length ≤ 2 := by
      have sub : V.filter (fun a => decide (touches a e)) ⊆ [e.1,e.2] := by
        intro a m
        simpa [touches] using of_decide_eq_true (List.mem_filter.mp m).2
      exact (nd.sublist List.filter_sublist).length_le_of_subset sub
    have t : mass V (fun a => if touches a e then 1 else 0) ≤ 2 := by
      have z := filtered V (fun _ => 1) (fun a => decide (touches a e))
      simp only [const,Nat.mul_one,decide_eq_true_eq] at z
      rwa [← z]
    simp only [star_cons,List.length_cons,Nat.mul_succ]
    rw [plus]
    exact Nat.add_le_add ih t

private theorem split_length (V : List Nat) (p : Nat → Bool) :
    (V.filter p).length + (V.filter fun a => !(p a)).length = V.length := by
  induction V with
  | nil => rfl
  | cons a V ih => cases h : p a <;> simp [h] <;> omega

private def cold (E : Graph) (V : List Nat) := V.filter fun a => decide (Free E a)

private theorem plenty (few : E.length ≤ 163*s) (nd : V.Nodup) (len : s ≤ V.length) :
    3*s ≤ 4*(cold E V).length := by
  let W := V.filter fun a => !decide (Free E a)
  have t : mass W (fun _ => cap) ≤ mass W (fun a => (star E a).length) := by
    apply Averaging.le
    intro a m
    have z := (List.mem_filter.mp m).2
    exact Nat.le_of_not_gt (fun l => by rw [decide_eq_true (show Free E a from l)] at z; contradiction)
  rw [const,Nat.mul_comm] at t
  have h := Nat.le_trans t (incidences E W (nd.sublist List.filter_sublist))
  have u : (cold E V).length + W.length = V.length := split_length V _
  unfold cap at h
  omega

def options (s : Nat) := pairs (List.range (3*s)) fun _ => List.range (3*s)

theorem options_length (s : Nat) : (options s).length = 3*s*(3*s) :=
  by simp [options,pairs_size _ _ (fun _ => List.length_range)]

theorem options_pos (h : 0 < s) : 0 < (options s).length := by
  rw [options_length]
  exact Nat.mul_pos (by omega) (by omega)

theorem legal_hit (m : e ∈ options s) (h : Hit E S e) : Legal (3*s) e := by
  obtain ⟨a,b⟩ := e
  have t := mem_pairs.mp m
  exact ⟨List.mem_range.mp t.1,List.mem_range.mp t.2,
    fun eq => h.1.2 (eq ▸ h.1.1)⟩

private def otherSide (s : Nat) (S : List Nat) :=
  (List.range (3*s)).filter fun i => !decide (i ∈ S)

private theorem other_many (lt : S.length ≤ 2*s) : s ≤ (otherSide s S).length := by
  let V := List.range (3*s)
  let A := V.filter fun i => decide (i ∈ S)
  have sub : A ⊆ S := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  have t : A.length ≤ S.length :=
    (List.nodup_range.sublist List.filter_sublist).length_le_of_subset sub
  have z : A.length + (otherSide s S).length = V.length := split_length V _
  simp only [V,List.length_range] at z
  omega

theorem many_hits (few : E.length ≤ 163*s) (sub : S.Sublist (List.range (3*s)))
    (lo : s ≤ S.length) (hi : S.length ≤ 2*s) :
    (options s).length ≤ 16 * ((options s).filter fun e => decide (Hit E S e)).length := by
  let A := cold E S
  let B := cold E (otherSide s S)
  let L := pairs A (fun _ => B)
  have sa := List.nodup_range.sublist sub
  have sb : (otherSide s S).Nodup := List.nodup_range.sublist List.filter_sublist
  have u : 3*s ≤ 4*A.length := plenty few sa lo
  have v : 3*s ≤ 4*B.length := plenty few sb (other_many hi)
  have nd : L.Nodup := pairs_nd (sa.sublist List.filter_sublist)
    (fun _ => sb.sublist List.filter_sublist)
  have inc : L ⊆ (options s).filter fun e => decide (Hit E S e) := by
    rintro ⟨a,b⟩ m
    obtain ⟨x,y⟩ := mem_pairs.mp m
    obtain ⟨p,q⟩ := List.mem_filter.mp x
    obtain ⟨r,t⟩ := List.mem_filter.mp y
    obtain ⟨j,o⟩ := List.mem_filter.mp r
    exact List.mem_filter.mpr ⟨mem_pairs.mpr ⟨sub.subset p,j⟩,
      decide_eq_true ⟨⟨p,by simpa using o⟩,of_decide_eq_true q,of_decide_eq_true t⟩⟩
  have len : L.length = A.length*B.length := pairs_size _ _ (fun _ => rfl)
  rw [options_length]
  apply Nat.le_trans (Nat.mul_le_mul u v)
  rw [Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul_left 16 (by rw [← len]; exact nd.length_le_of_subset inc)

end
end Beavers.Tseitin
