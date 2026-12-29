import Beavers.TenDegree
import Beavers.SingularWidth

/-! If a binary occurs in a putative counterexample, its two signs
must each occur twice. Satisfying either leaves a singular variable.
An expensive elimination forces the unique clause to be short, so
the other split has two successive unit steps. -/
namespace Beavers.Small.Ten.Bad
open Classical
open Nine (Binary)

variable {F A L C l k} (h : Bad F A L) (e : Binary F A L C l k)
include h e

theorem forced {i} (lo : i ≤ freq F (flip l)) :
    Prove F (add l A) (profile 3 (10-i-1)+1) := by
  obtain ⟨v,_,x⟩ := h.core.live C e.mem
  have := shrink_vars (lit_mem e.a e.p) h.core.nd
  have := e.width
  have := freq_add F (flip l)
  have := h.len
  exact unit_bound (m := 10-i) (h.core.toProblem.unset e.a) drop_sub
    (in_drop.mpr ⟨e.mem,(h.core.live C e.mem).opposite e.p⟩) v x (by omega) (by omega)
    (by rw [List.length_erase_of_mem e.a,h.dim]; exact profile_ok _ _)

theorem shape : freq F l = 2 ∨ (freq F l = 3 ∧ freq F (flip l) = 2) := by
  have := h.full l e.a
  have y := h.full (flip l) e.a
  by_cases big : 4 ≤ freq F l
  · exact False.elim (h.hard (split (h.forced e y) (h.side e.a big) (by decide)))
  by_cases three : 3 ≤ freq F l
  · by_cases high : 3 ≤ freq F (flip l)
    · exact False.elim (h.hard (split (h.forced e high) (h.side e.a three) (by decide)))
    omega
  omega

theorem losses :
    1 ≤ freq (dropLit F l) k ∧ freq (dropLit F l) k < freq F k ∧
    1 ≤ freq (dropLit F l) (flip k) ∧
    freq (dropLit F l) (flip k) + freq F l ≤ freq F (flip k) + 1 := by
  have g := h.restrict e.a (show freq F l ≤ 3 by have := h.shape e; omega)
  have a := (List.mem_erase_of_ne e.ne).mpr e.b
  exact ⟨occurs_iff.mp (g.occurs (l := k) a),freq_decrease e.mem e.p e.q,
    occurs_iff.mp (g.occurs (l := flip k) a),h.core.binary_loss h.sat e.b e.mem e.q e.sub⟩

omit e in
private theorem eliminate {l j} (a : l.1 ∈ L) (low : freq F l = 2) (m : j.1 ∈ L.erase l.1)
    (one : freq (dropLit F l) (flip j) = 1) :
    Prove F (add (flip l) A) (6 + freq (dropLit F l) j) := by
  have g := h.restrict a (show freq F l ≤ 3 by omega)
  have := freq_add F l
  have := h.len
  apply in_larger (G := dropLit F l) _ drop_sub
  apply g.elim_cost m one
  intro T z r
  exact profile_ok 3 7 z.toProblem (List.Subset.refl _)
    (by rw [List.length_erase_of_mem m,List.length_erase_of_mem a,h.dim]) (by omega)

theorem elim (low : freq F l = 2) (two : freq F k = 2) :
    Prove F (add (flip l) A) (6 + freq (dropLit F l) (flip k)) := by
  have := h.losses e
  exact h.eliminate e.a low ((List.mem_erase_of_ne e.ne).mpr e.b) (by rw [flip_flip]; omega)

theorem expensive (low : freq F l = 2) (big : 3 ≤ freq F (flip l)) :
    freq F k = 2 ∧ 3 ≤ freq (dropLit F l) (flip k) ∧ 4 ≤ freq F (flip k) := by
  have u : Prove F (add l A) 6 := h.forced e big
  have t := h.losses e
  rcases h.shape e.rev with two | ⟨three,small⟩
  · by_cases cheap : freq (dropLit F l) (flip k) ≤ 2
    · exact False.elim (h.hard (split u (h.elim e low two) (by omega)))
    omega
  have v := h.eliminate (j := k) e.a low ((List.mem_erase_of_ne e.ne).mpr e.b) (by omega)
  exact False.elim (h.hard (split u v (by omega)))

theorem low : freq F l = 2 := by
  rcases h.shape e with t | ⟨x,y⟩
  · exact t
  have := h.losses e
  have z : 3 ≤ freq F (flip k) := by omega
  have t := h.shape e.rev
  exact (h.expensive e.rev (by omega) z).1

theorem high : freq F (flip l) = 4 := by
  have x := h.low e
  have y := h.low e.rev
  have a := h.full (flip l) e.a
  have b := h.full (flip k) e.b
  have t := h.losses e
  by_cases cheap : freq F (flip k) = 2
  · exact False.elim (h.hard (split (show Prove F (add l A) 7 from h.forced e a)
      (h.elim e x y) (by omega)))
  have := h.expensive e.rev y (by omega)
  have := h.max (l := flip k) e.b (h.full _ e.b)
  by_cases big : 5 ≤ freq F (flip l)
  · exact False.elim (h.hard (split (show Prove F (add l A) 4 from h.forced e big)
      (h.elim e x y) (by omega)))
  omega

theorem impossible : False := by
  have x := h.low e
  have y := h.low e.rev
  have u := h.high e
  have z := h.expensive e x (by omega)
  have g := h.restrict e.a (show freq F l ≤ 3 by omega)
  have a := (List.mem_erase_of_ne e.ne).mpr e.b
  obtain ⟨D,d,p⟩ := g.occurs (l := k) a
  have one : freq (dropLit F l) k = 1 := by have := h.losses e; omega
  have bound := g.singular_width a d p one
  rw [List.length_erase_of_mem e.a,h.dim] at bound
  have short : (vars D (L.erase l.1)).length ≤ 2 := by
    apply Nat.le_of_not_gt
    intro w
    have le : 2^(5-1-(vars D (L.erase l.1)).length) ≤ 2^1 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have v := h.core.live D (drop_sub d)
  have c := in_drop.mpr (show D ∈ dropLit F (flip k) ∧ ¬ D l from
    ⟨in_drop.mpr ⟨drop_sub d,v.opposite p⟩,(in_drop.mp d).2⟩)
  have m := (List.mem_erase_of_ne (Ne.symm e.ne)).mpr e.a
  have t := (h.core.toProblem.unset e.b).set m
  have := shrink_vars (lit_mem a p) g.nd
  obtain ⟨w,_,bad⟩ := v
  have sub : dropLit (dropLit F (flip k)) l ⊆ F := List.Subset.trans drop_sub drop_sub
  have cost := unit_bound (m := 10) (k := 3) t sub c w bad
    (by rw [List.erase_comm]; omega)
    (by have := (h.core.nodup.sublist (List.filter_sublist.trans List.filter_sublist)).length_le_of_subset sub
        rw [h.len] at this; exact this)
    (by rw [List.length_erase_of_mem m,List.length_erase_of_mem e.b,h.dim]; exact profile_ok 2 9)
  have cheap : Prove F (add k A) 5 := split (k := 0) (Prove.leaf e.mem e.rev.sub) cost (by decide)
  have := h.losses e.rev
  exact h.hard (split cheap (h.elim e.rev y x) (by omega))

omit e in
theorem wide (C) (c : C ∈ F) : 3 ≤ (vars C L).length := by
  apply Nat.lt_of_not_ge
  intro small
  have := h.core.width h.unit c
  obtain ⟨i,m⟩ := List.exists_mem_of_length_pos (show 0 < (vars C L).length by omega)
  obtain ⟨a,p⟩ := mem_vars.mp m
  obtain ⟨b,t⟩ : ∃ b, C (i,b) := p.elim (fun q => ⟨true,q⟩) (fun q => ⟨false,q⟩)
  obtain ⟨j,r,ne,q,s⟩ := h.core.binary_other h.unit a c t small
  exact h.impossible (show Binary F A L C (i,b) j from ⟨c,a,r,ne,t,q,s,small⟩)

end Beavers.Small.Ten.Bad
