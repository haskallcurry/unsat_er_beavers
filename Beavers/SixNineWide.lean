import Beavers.Partition
import Beavers.CoreStep
import Beavers.FiveEightUpper

/-! A hypothetical counterexample on six variables and nine clauses
must be nonsingular and contain a binary. -/
namespace Beavers.Small.SixNine
open Classical

structure Bad (F A L) : Prop where
  core : Core F A L
  sat : Saturated F A L
  dim : L.length = 6
  len : F.length = 9
  hard : ¬ Prove F A 13

variable {F A L} (h : Bad F A L)
include h

theorem Bad.unit : ¬ HasUnit F A := by
  intro u
  have t := CoreStep.unit h.core u h.dim h.len (r := 10)
    (fun s a b => five_eight_ten s a b)
  exact h.hard (t.mono (by decide))

theorem Bad.max {l} (a : l.1 ∈ L) (lo : 2 ≤ freq F (flip l)) : freq F l ≤ 4 := by
  apply Nat.le_of_not_gt
  intro big
  have := freq_add F l
  have := freq_add F (flip l)
  have := h.len
  exact h.hard (split (seven (h.core.toProblem.unset a).toState drop_sub (by omega))
    (by_clauses 4 (h.core.toProblem.set a).toState drop_sub (by omega)) (by decide))

theorem Bad.full : Full F L := by
  apply byContradiction
  intro no
  obtain ⟨l,j,_,_,a,b,_,_,_,one,two,le,_⟩ := h.core.singular_pivot h.sat h.unit no
  have := h.len
  have z := h.core.elim_cost (l := flip l) (k := 10) a (by rwa [flip_flip]) (by
    intro G g e
    exact five_eight_ten g (by simp only [flip,List.length_erase_of_mem a,h.dim]) (by omega))
  have := h.max b two
  rw [degree_eq F l] at le
  exact h.hard (z.mono (by omega))

theorem Bad.restrict {l} (a : l.1 ∈ L) (t : freq F l ≤ 3) :
    Core (dropLit F l) (add (flip l) A) (L.erase l.1) :=
  CoreStep.FullInput.restrict ⟨h.core,h.sat,h.dim,h.len,h.full,h.unit⟩ a t

theorem Bad.low {l} (a : l.1 ∈ L) (t : 3 ≤ freq F l) : freq F (flip l) = 2 := by
  have cheap {j} (b : j.1 ∈ L) (u : 3 ≤ freq F j) : Prove F (add (flip j) A) 5 := by
    have := freq_add F j
    have := h.len
    by_cases small : freq F j ≤ 3
    · have e : (L.erase j.1).length = 5 := by rw [List.length_erase_of_mem b,h.dim]
      have p := (h.restrict b small).one (by omega)
      rw [e] at p
      exact in_larger p drop_sub
    exact by_clauses 5 (h.core.toProblem.set b).toState drop_sub (by omega)
  have := h.full (flip l) a
  by_cases big : 3 ≤ freq F (flip l)
  · have p := cheap (j := flip l) a big
    rw [flip_flip] at p
    exact False.elim (h.hard (split p (cheap a t) (by decide)))
  omega

/-- At width at least three, splitting a sign occurring three times
leaves six clauses on five variables. At most two clauses shorten.
The volume bound is tight, forcing a variable in every remaining
clause. No such variable can have degree six in the original problem. -/
theorem Bad.binary : ∃ C ∈ F, (vars C L).length ≤ 2 := by
  apply byContradiction
  intro no
  have wide (C) (c : C ∈ F) : 3 ≤ (vars C L).length :=
    Nat.lt_of_not_ge (fun w => no ⟨C,c,w⟩)
  have bound (l : Lit) (a : l.1 ∈ L) :
      32 ≤ volume (dropLit F l) (L.erase l.1) ∧
      volume (dropLit F l) (L.erase l.1) + 4*freq F l ≤ 36 + 4*freq F (flip l) := by
    have t := (h.core.toProblem.set a).volume_le
    rw [List.length_erase_of_mem a,h.dim] at t
    have x := wide_volume (r := 2) h.core.nd h.dim a wide
    rw [h.len] at x
    exact ⟨t,x⟩
  have degree5 (i) (m : i ∈ L) : degree F i ≤ 5 := by
    have := bound (i,true) m
    have := bound (i,false) m
    by_cases big : 3 ≤ freq F (i,true)
    · have y := h.low m big
      change freq F (i,false) = 2 at y
      simp only [flip,Bool.not_true,Bool.not_false] at *
      unfold degree; omega
    by_cases big' : 3 ≤ freq F (i,false)
    · have y := h.low m big'
      change freq F (i,true) = 2 at y
      simp only [flip,Bool.not_true,Bool.not_false] at *
      unfold degree; omega
    unfold degree; omega
  have twice (l : Lit) (m : l.1 ∈ L) : freq F l ≤ 2 := by
    apply Nat.le_of_not_gt
    intro high
    have low := h.low m high
    obtain ⟨a,b⟩ := bound l m
    have s := h.restrict (l := l) m (by omega)
    have dim : (L.erase l.1).length = 5 := by rw [List.length_erase_of_mem m,h.dim]
    have := h.len
    have := freq_add F l
    obtain ⟨j,u,e⟩ := s.partition_root (by rw [dim]; omega) (by omega) (by omega)
    have d := degree5 j (List.mem_of_mem_erase u)
    have := freq_drop (F := F) (l := l) (j := (j,true))
    have := freq_drop (F := F) (l := l) (j := (j,false))
    unfold degree at d e; omega
  have upper := Eight.sum_bound (f := degree F) (L := L) (m := 4)
    (fun i a => Nat.add_le_add (twice (i,true) a) (twice (i,false) a))
  have lower := Eight.wide_sum wide
  rw [h.dim] at upper
  rw [h.len] at lower
  omega

end Beavers.Small.SixNine
