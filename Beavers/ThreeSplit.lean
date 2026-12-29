import Beavers.OneConflict
import Beavers.CoreStep

/-! Splitting a frequent literal at deficiency three. If the branch
of deficiency one is large, the other branch cannot be extremal at
deficiency two. Two clauses deleted from the latter must conflict. -/
namespace Beavers.Small
open Classical

namespace ThreeSplit

structure Instance (F A L) : Prop where
  core : Core F A L
  sat : Saturated F A L
  no : ¬ HasUnit F A
  dim : 5 ≤ L.length
  len : F.length = L.length+3
  high : ∀ i ∈ L, 4 ≤ degree F i

variable {F A L l} (h : Instance F A L)
include h

theorem small {k} (m : k.1 ∈ L) (few : freq F k ≤ 3) :
    Core (dropLit F k) (add (flip k) A) (L.erase k.1) :=
  h.core.restrict h.sat m (fun i a _ => Nat.lt_of_lt_of_le (by omega) (h.high i a))

theorem three (a : l.1 ∈ L) (t : freq F l = 3) :
    Prove F (add (flip l) A) (L.length-1) := by
  have x := small h a (show freq F l ≤ 3 by omega)
  have := h.len
  have := h.dim
  have := freq_add F l
  have len : (L.erase l.1).length = L.length-1 := List.length_erase_of_mem a
  have size : (dropLit F l).length = (L.erase l.1).length+1 := by rw [len]; omega
  exact in_larger ((x.one size).mono (Nat.le_of_eq len)) drop_sub

/-- A sign of frequency at least three. Losing variables can raise
the deficiency to two only if at least two variables disappear. -/
theorem frequent (a : l.1 ∈ L) (t : 3 ≤ freq F l) :
    Prove F (add (flip l) A) (max (L.length-1) (2*L.length-7)) := by
  by_cases eq : freq F l = 3
  · exact (three h a eq).mono (by omega)
  obtain ⟨K,T,z⟩ := Expansion.side h.core h.sat a
  have := h.len
  have := freq_add F l
  have := z.sum
  have := z.core.tarsi
  obtain ⟨lo,p⟩ := z.count h.core h.high (by omega)
  by_cases one : (dropLit F l).length = K.length+1
  · exact in_larger ((z.core.one one).mono (by omega)) drop_sub
  exact in_larger ((z.core.two (by omega)).mono (by omega)) drop_sub

/-- The two clauses containing ¬l have a conflict on another variable.
If either sign of that variable occurs at most twice, it becomes
singular in the restriction setting l false. -/
theorem loss {K} (a : l.1 ∈ L) (two : freq F (flip l) = 2)
    (g : Core (dropLit F l) (add (flip l) A) K) (sub : K ⊆ L.erase l.1)
    (one : (dropLit F l).length = K.length+1)
    (low : ∀ j : Lit, j.1 ∈ L → 3 ≤ freq F j → freq F (flip j) ≤ 2) :
    ∃ j : Lit, j.1 ∈ K ∧ freq (dropLit F (flip l)) j ≤ 1 := by
  obtain ⟨C,c,p⟩ := h.core.occurs (l := flip l) a
  obtain ⟨D,d,q,ne⟩ := h.core.second (Nat.le_of_eq two.symm) C
  obtain ⟨j,m,v,w⟩ := h.core.side_conflict h.sat g sub one c d ne p q
  have := freq_decrease c p v
  have := freq_decrease d q w
  by_cases high : 3 ≤ freq F j
  · have := low j (List.mem_of_mem_erase (sub m)) high
    exact ⟨flip j,m,by omega⟩
  exact ⟨j,m,by omega⟩

/-- Cost of the split on the most frequent literal when no variable
has at least three occurrences in each polarity. -/
theorem split_top (a : l.1 ∈ L) (big : 3 ≤ freq F l)
    (top : ∀ j : Lit, j.1 ∈ L → freq F j ≤ freq F l)
    (low : ∀ j : Lit, j.1 ∈ L → 3 ≤ freq F j → freq F (flip j) ≤ 2) :
    Prove F A (3*L.length-1-freq F l) := by
  have opp := h.core.max_opposite h.sat h.no a top
  have two : freq F (flip l) = 2 := Nat.le_antisymm (low l a big) opp
  obtain ⟨K,T,z⟩ := Expansion.side h.core h.sat a
  have := h.len
  have := h.dim
  have := z.sum
  have := z.core.tarsi
  have := freq_add F l
  have ge : T.length+2 ≤ freq F l := by
    by_cases pos : 0 < T.length
    · exact (z.count h.core h.high pos).1
    omega
  by_cases eq : T.length+2 = freq F l
  · obtain ⟨proj,all⟩ := (z.count h.core h.high (by omega)).2 (by omega)
    have := freq_add F (flip l)
    have := CoreStep.degree_le h.core l
    exact split (z.other h.core h.sat a proj all top eq.symm)
      (in_larger (z.core.two (by omega)) drop_sub) (by omega)
  have one : (dropLit F l).length = K.length+1 := by omega
  obtain ⟨j,m,p⟩ := loss h a two z.core z.small one low
  have g := small (k := flip l) h a (show freq F (flip l) ≤ 3 by omega)
  simp only [flip_flip,show (flip l).1 = l.1 from rfl] at g
  have := freq_add F (flip l)
  have len : (L.erase l.1).length = L.length-1 := List.length_erase_of_mem a
  have cheap := g.two_short (j := j) (by omega) (z.small m) (by omega)
  exact split (in_larger cheap drop_sub) (in_larger (z.core.one one) drop_sub) (by omega)

end ThreeSplit
end Beavers.Small
