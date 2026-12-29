import Beavers.Overhead

/-! At the packing bound there is no room to use a line twice.
Any subadditive weight that is at most one on the inputs must then
be at most the packing size on the empty clause. -/
namespace Beavers
open Classical

def Weight (F : CNF) (w : Clause → Nat) :=
  (∀ C ∈ F, w C ≤ 1) ∧ ∀ C D i, w (resolve C D i) ≤ w C + w D

private theorem need {F G r e W} (pk : Packing F W) (d : Derive F G r e)
    {L : CNF} (s : L ⊆ G) (u : Unsat L) : W.length ≤ L.length + r := by
  obtain ⟨S,h,t,f⟩ := d.support L s
  apply Nat.le_trans _ t
  apply pk.size h
  intro v m
  obtain ⟨x,g⟩ := f v m
  exact u x g

private theorem tight {F G r W w} (pk : Packing F W) (h : Weight F w) (d : Derive F G r 0)
    (L : CNF) (s : L ⊆ G) (u : Unsat L) (t : L.length+r ≤ W.length) :
    (L.map w).sum ≤ W.length := by
  generalize he : 0 = e at d
  induction d generalizing L with
  | start =>
    have aux (T : CNF) (sub : T ⊆ F) : (T.map w).sum ≤ T.length := by
      induction T with
      | nil => simp
      | cons C T ih =>
        obtain ⟨c,m⟩ := List.cons_subset.mp sub
        have := h.1 C c
        have := ih m
        simp only [List.map_cons,List.sum_cons,List.length_cons]; omega
    exact Nat.le_trans (aux L s) t
  | ext => contradiction
  | @res G r _ C D i prev c b _ _ ih =>
    let R := resolve C D i
    by_cases hr : R ∈ L
    · obtain ⟨P,Q,eq⟩ := List.mem_iff_append.mp hr
      have nd : R ∉ P ++ Q := by
        intro a
        have m : P ++ Q ⊆ R :: G := by
          intro X x
          apply s; rw [eq]
          simp at x ⊢; grind
        have uns : Unsat (P ++ Q) := by
          intro v p
          apply u v
          intro X x
          apply p
          rw [eq] at x
          simp at x a ⊢; grind
        have := need pk (prev.res c b (i := i) (by assumption) (by assumption)) m uns
        simp only [eq,List.length_append,List.length_cons] at t this
        omega
      have m : P ++ Q ⊆ G := by
        intro X x
        have a : X ∈ L := by rw [eq]; simp at x ⊢; grind
        exact (List.mem_cons.mp (s a)).resolve_left (by rintro rfl; contradiction)
      have uns : Unsat (C :: D :: (P ++ Q)) := by
        intro v p
        apply u v
        intro X x
        by_cases z : X = R
        · rw [z]; exact sat_resolve i (p C (by simp)) (p D (by simp))
        · apply p
          rw [eq] at x
          simp at x ⊢; grind
      have a := ih (C :: D :: (P ++ Q)) (by simp [List.cons_subset,c,b,m]) uns
        (by simp only [eq,List.length_append,List.length_cons] at t ⊢; omega) he
      have step : w R ≤ w C + w D := h.2 C D i
      rw [eq]
      simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at a ⊢
      omega
    · exact ih L (fun _ m => (List.mem_cons.mp (s m)).resolve_left
        (by rintro rfl; contradiction)) u (by omega) he

theorem tight_lower {F G r W w} (pk : Packing F W) (h : Weight F w)
    (hi : W.length < w empty) (d : Derive F G r 0) (a : empty ∈ G) : W.length ≤ r := by
  apply Nat.le_of_not_gt
  intro lt
  have t := tight pk h d [empty] (by simpa) (by simp [Unsat,Models,Sat,empty])
    (by simp; omega)
  simp at t
  omega

end Beavers
