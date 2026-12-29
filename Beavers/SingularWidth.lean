import Beavers.Structure
import Beavers.Near

/-! The other polarity of a singular literal can appear at most as
many times as there are assignments falsifying its unique clause. -/
namespace Beavers.Small
open Classical

private def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

private theorem words_length (n) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words,ih,Nat.pow_succ]; omega

private theorem words_mem (v : Assignment) (L : List Nat) : L.map v ∈ words L.length := by
  induction L with
  | nil => simp [words]
  | cons i L ih =>
    rw [List.map_cons,List.length_cons,words]
    cases v i
    · exact List.mem_append_left _ (List.mem_map_of_mem ih)
    · exact List.mem_append_right _ (List.mem_map_of_mem ih)

theorem Core.private_point {F A L} (s : Core F A L) {X} (x : X ∈ F) :
    ∃ v, ¬ Sat v A ∧ ¬ Sat v X ∧ ∀ Y ∈ F, Y ≠ X → Sat v Y := by
  obtain ⟨v,q,m⟩ : ∃ v, ¬ Sat v A ∧ Models v (F.erase X) := by
    apply byContradiction
    intro no
    have z : State (F.erase X) A := ⟨s.valid,fun v q m => no ⟨v,q,m⟩⟩
    have le := s.minimal _ List.erase_subset z
    have := List.length_pos_of_mem x
    rw [List.length_erase_of_mem x] at le; omega
  have good (Y) (y : Y ∈ F) (ne : Y ≠ X) := m Y ((List.mem_erase_of_ne ne).mpr y)
  refine ⟨v,q,fun h => s.cover v q ?_,good⟩
  intro Y y
  by_cases e : Y = X
  · exact e.symm ▸ h
  exact good Y y e

/-- Each private point of a clause containing the opposite sign
maps into the face of the unique clause by flipping the pivot. -/
theorem Core.singular_width {F A L l D} (s : Core F A L) (a : l.1 ∈ L)
    (d : D ∈ F) (p : D l) (one : freq F l = 1) :
    freq F (flip l) ≤ 2^(L.length - (vars D L).length) := by
  let T := F.filter fun X => decide (X (flip l))
  let R := L.filter fun i => !(decide (D (i,true) ∨ D (i,false)))
  have len : R.length = L.length - (vars D L).length := by
    have sum (K : List Nat) :
        (K.filter fun i => !(decide (D (i,true) ∨ D (i,false)))).length +
          (vars D K).length = K.length := by
      induction K with
      | nil => rfl
      | cons i K ih =>
        by_cases e : D (i,true) <;> by_cases f : D (i,false) <;>
          simp [vars,e,f] at ih ⊢ <;> omega
    have : R.length + (vars D L).length = L.length := sum L
    omega
  have ex (X : Clause) : ∃ v, X ∈ T → ¬ Sat v A ∧ ¬ Sat v X ∧
      (∀ Y ∈ F, Y ≠ X → Sat v Y) ∧ ¬ Sat (setVar v l.1 (!l.2)) D := by
    by_cases m : X ∈ T
    · obtain ⟨x,b⟩ := List.mem_filter.mp m
      have q := of_decide_eq_true b
      obtain ⟨v,h,n,t⟩ := s.private_point x
      refine ⟨v,fun _ => ⟨h,n,t,?_⟩⟩
      intro sat
      apply s.cover (setVar v l.1 (!l.2))
      · rintro ⟨j,r,u⟩
        have ne : j.1 ≠ l.1 := fun e => s.free j.1 (e.symm ▸ a) _ r
        exact h ⟨j,r,by simpa [setVar,ne] using u⟩
      intro Y y
      by_cases yd : Y = D
      · exact yd.symm ▸ sat
      by_cases z : Y (flip l)
      · exact ⟨flip l,z,by simp [setVar,flip]⟩
      obtain ⟨j,r,u⟩ := t Y y (by rintro rfl; contradiction)
      have ne : j.1 ≠ l.1 := ne_of_flip
        (by rintro rfl; exact yd (eq_of_once (Nat.le_of_eq one) y d r p))
        (by rintro rfl; contradiction)
      exact ⟨j,r,by simpa [setVar,ne] using u⟩
    exact ⟨fun _ => false,fun u => False.elim (m u)⟩
  obtain ⟨v,h⟩ := axiomOfChoice ex
  have nd : T.Nodup := s.nodup.sublist List.filter_sublist
  have inj : (T.map fun X => R.map (v X)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro X Y x y ne eq
    obtain ⟨_,bad,good,u⟩ := h X x
    obtain ⟨z,n,_,w⟩ := h Y y
    obtain ⟨j,r,t⟩ := good Y (List.mem_filter.mp y).1 (Ne.symm ne)
    have diff : v X j.1 ≠ v Y j.1 := fun e => n ⟨j,r,e.symm.trans t⟩
    have free := (s.scope Y (List.mem_filter.mp y).1 j r).resolve_left
      (fun p => (h X x).1 ⟨j,p,t⟩)
    have other : j.1 ≠ l.1 := by
      intro e
      rw [e] at diff
      have b : v X l.1 ≠ !l.2 := fun q => bad ⟨_,of_decide_eq_true (List.mem_filter.mp x).2,q⟩
      have c : v Y l.1 ≠ !l.2 := fun q => n ⟨_,of_decide_eq_true (List.mem_filter.mp y).2,q⟩
      cases bx : v X l.1 <;> cases by' : v Y l.1 <;> simp [bx,by'] at b c diff <;> grind
    have miss := Near.missing (i := j.1) u w (by simpa [setVar,other] using diff)
    exact diff (List.map_inj_left.mp eq _ (List.mem_filter.mpr
      ⟨free,by simp [miss true,miss false]⟩))
  have sub : (T.map fun X => R.map (v X)) ⊆ words R.length := by
    intro U m
    obtain ⟨X,x,rfl⟩ := List.mem_map.mp m
    exact words_mem _ _
  have bound := inj.length_le_of_subset sub
  rw [List.length_map,words_length,len] at bound
  exact bound

end Beavers.Small
