import Beavers.SevenTenUpper
import Beavers.RootVolume

/-! Restrictions of a hypothetical hard formula at (7,10). -/
namespace Beavers.Small.SevenTen
open Classical

structure Bad (F A L) : Prop extends ThreeSplit.Instance F A L where
  size : L.length = 7
  hard : ¬ Prove F A 15

namespace Bad
variable {F A L l} (h : Bad F A L)
include h

theorem ten : F.length = 10 := h.len.trans (by rw [h.size])

theorem low (j : Lit) (a : j.1 ∈ L) (t : 3 ≤ freq F j) : freq F (flip j) ≤ 2 := by
  apply Nat.le_of_not_gt
  intro u
  have p := ThreeSplit.balanced h.toInstance a t u
  rw [h.size] at p
  exact h.hard p

theorem max (j : Lit) (a : j.1 ∈ L) : freq F j ≤ 4 := by
  obtain ⟨k,b,top⟩ := Core.some_max (F := F) a
  have := top j a
  apply Nat.le_of_not_gt
  intro u
  have p := ThreeSplit.split_top h.toInstance b (by omega) top h.low
  rw [h.size] at p
  exact h.hard (p.mono (by omega))

/-- If four clauses disappear, one variable must disappear as well.
Losing two would separate off a four-clause problem. -/
theorem four (a : l.1 ∈ L) (t : freq F l = 4) :
    ∃ K, K ⊆ L.erase l.1 ∧ Core (dropLit F l) (add (flip l) A) K ∧ K.length = 5 := by
  obtain ⟨K,T,z⟩ := Expansion.side h.core h.sat a
  have := z.sum
  have := z.core.tarsi
  have := h.size
  have := h.ten
  have := freq_add F l
  obtain ⟨ge,p⟩ := z.count h.core h.high (by omega)
  by_cases eq : T.length = 2
  · obtain ⟨proj,all⟩ := p (by omega)
    have top (j : Lit) (m : j.1 ∈ L) : freq F j ≤ freq F l := t.symm ▸ h.max j m
    exact False.elim (h.hard (split (z.other h.core h.sat a proj all top (by omega))
      (in_larger (z.core.two (by omega)) drop_sub) (by omega)))
  exact ⟨K,z.small,z.core,by omega⟩

/-- A singular variable forces a binary containing a literal of frequency
four. Splitting on this literal leaves a unit on one side. The two
opposite clauses conflict on a different variable, which is still
singular after propagating the unit. -/
theorem full : Full F L := by
  apply byContradiction
  intro no
  obtain ⟨l,j,C,c,a,b,ne,p,q,once,ge,le,u⟩ := h.core.singular_pivot h.sat h.no no
  have := h.high l.1 a
  have := h.max j b
  have four : freq F j = 4 := by omega
  have bin := u (by omega)
  have := h.low j b (by omega)
  have two : freq F (flip j) = 2 := by omega
  obtain ⟨K,sub,g,e⟩ := h.four b four
  have := h.ten
  have := h.size
  have := freq_add F j
  have one : (dropLit F j).length = K.length+1 := by omega
  obtain ⟨k,m,t⟩ := ThreeSplit.loss h.toInstance b two g sub one h.low
  have diff : k.1 ≠ l.1 := by
    intro eq
    rw [eq] at m
    obtain ⟨D,d,x⟩ := g.occurs (l := l) m
    have := eq_of_once (Nat.le_of_eq once) c (drop_sub d) p x
    subst D
    exact (in_drop.mp d).2 q
  have z := ThreeSplit.small (k := flip j) h.toInstance b (by omega)
  simp only [flip_flip,show (flip j).1 = j.1 from rfl] at z
  have i : l.1 ∈ L.erase j.1 := (List.mem_erase_of_ne ne).mpr a
  have r := in_drop.mpr ⟨c,(h.core.live C c).opposite q⟩
  have small := z.unit_step i r p bin
  have := z.unit_once i r bin
  have := freq_add F (flip j)
  have := freq_add (dropLit F (flip j)) l
  have d : (L.erase j.1).length = 6 := by rw [List.length_erase_of_mem b,h.size]
  have d' : ((L.erase j.1).erase l.1).length = 5 := by rw [List.length_erase_of_mem i,d]
  have := freq_drop (F := dropLit F (flip j)) (l := l) (j := k)
  have cheap := small.two_short (j := k) (by omega) ((List.mem_erase_of_ne diff).mpr (sub m))
    (by omega)
  exact h.hard (split (split (k := 0) (t := 9) (Prove.leaf c bin)
    (in_larger cheap (List.Subset.trans drop_sub drop_sub)) (by omega))
    (in_larger (g.one one) drop_sub) (by omega))

theorem tight (a : l.1 ∈ L) (big : 3 ≤ freq F l) :
    Prove (dropLit F l) (add (flip l) A) ((dropLit F l).length-1) := by
  have := h.ten
  have := h.size
  have := freq_add F l
  have := h.max l a
  by_cases t : freq F l = 4
  · obtain ⟨K,_,s,d⟩ := h.four a t
    exact (s.one (by omega)).mono (by omega)
  have s := ThreeSplit.small (k := l) h.toInstance a (by omega)
  have d : (L.erase l.1).length = 6 := by rw [List.length_erase_of_mem a,h.size]
  exact (s.one (by omega)).mono (by omega)

end Bad
end Beavers.Small.SevenTen
