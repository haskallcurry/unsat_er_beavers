import Beavers.SixNineWide
import Beavers.NineUpper

/-! Any saturated counterexample on six variables and ten clauses
is nonsingular. If every clause has width at least three, one of
them is ternary by the volume bound. -/
namespace Beavers.Small.SixTen
open Classical

structure Bad (F A L) : Prop where
  core : Core F A L
  sat : Saturated F A L
  dim : L.length = 6
  len : F.length = 10
  hard : ¬ Prove F A 16

namespace Bad
variable {F A L} (h : Bad F A L)
include h

theorem unit : ¬ HasUnit F A := fun u =>
  h.hard ((CoreStep.unit h.core u h.dim h.len (r := 13)
    (fun s a b => five_nine_core s a b)).mono (by decide))

theorem singular {l} (a : l.1 ∈ L) (one : freq F l = 1) : 4 ≤ freq F (flip l) := by
  have := h.len
  have p := h.core.elim_cost (l := flip l) (k := 13) a (by rwa [flip_flip]) (by
    intro G g e
    exact five_nine_core g (by simp only [flip,List.length_erase_of_mem a,h.dim]) (by omega))
  exact Nat.le_of_not_gt fun small => h.hard (p.mono (by omega))

theorem high (i : Nat) (m : i ∈ L) : 4 ≤ degree F i := by
  have := occurs_iff.mp (h.core.occurs (l := (i,true)) m)
  have := occurs_iff.mp (h.core.occurs (l := (i,false)) m)
  unfold degree
  by_cases a : freq F (i,true) = 1
  · have z : 4 ≤ freq F (i,false) := h.singular m a
    omega
  by_cases b : freq F (i,false) = 1
  · have z : 4 ≤ freq F (i,true) := h.singular m b
    omega
  omega

/-- When five clauses disappear on one side, at most eight remain
on the other. In the case of eight the other five variables all
survive, so the exact-dimension ten-step bound applies. -/
theorem max {l} (a : l.1 ∈ L) (lo : 2 ≤ freq F (flip l)) : freq F l ≤ 4 := by
  apply Nat.le_of_not_gt
  intro big
  have := freq_add F l
  have := freq_add F (flip l)
  have := h.len
  have cheap := by_clauses 5 (h.core.toProblem.set a).toState drop_sub (by omega)
  apply h.hard
  by_cases high : 3 ≤ freq F (flip l)
  · exact split (seven (h.core.toProblem.unset a).toState drop_sub (by omega)) cheap (by decide)
  have g := h.core.restrict (l := flip l) h.sat a
    (fun i m _ => Nat.lt_of_lt_of_le (by omega) (h.high i m))
  rw [flip_flip] at g
  exact split (in_larger (five_eight_ten g (by simp only [flip,List.length_erase_of_mem a,h.dim])
    (by omega)) drop_sub) cheap (by decide)

theorem full : Full F L := by
  apply byContradiction
  intro no
  obtain ⟨l,j,_,_,a,b,_,_,_,one,two,le,_⟩ := h.core.singular_pivot h.sat h.unit no
  have := h.max b two
  have := h.singular a one
  rw [degree_eq F l] at le
  omega

theorem short : ∃ C ∈ F, (vars C L).length ≤ 3 := by
  apply byContradiction
  intro no
  have small (G : CNF) (s : G ⊆ F) : volume G L ≤ 4 * G.length := by
    induction G with
    | nil => exact Nat.le_refl _
    | cons C G ih =>
      obtain ⟨c,m⟩ := List.cons_subset.mp s
      have := ih m
      have t : 4 ≤ (vars C L).length := Nat.lt_of_not_ge (fun u => no ⟨C,c,u⟩)
      have := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show L.length - (vars C L).length ≤ 2 by rw [h.dim]; omega)
      rw [volume_cons,List.length_cons]
      omega
  have := small F (List.Subset.refl _)
  have p := h.core.toProblem.volume_le
  rw [h.dim] at p
  have := h.len
  omega

end Bad
end Beavers.Small.SixTen
