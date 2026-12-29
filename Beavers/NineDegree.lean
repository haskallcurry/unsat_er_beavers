import Beavers.Shared
import Beavers.SixWidth

/-! Local restrictions on a hypothetical five-variable counterexample
to the thirteen-step bound. -/
namespace Beavers.Small.Nine
open Classical FourSeven

structure Bad (F A L) : Prop where
  core : Core F A L
  sat : Saturated F A L
  dim : L.length = 5
  len : F.length = 9
  hard : ¬ Prove F A 13

variable {F A L} (h : Bad F A L)
include h

theorem Bad.unit : ¬ HasUnit F A := by
  rintro ⟨C,c,⟨v,_,x⟩,l,t⟩
  have le : (vars C L).length ≤ 1 :=
    width_le (R := [l.1]) h.core.free h.core.nd (by
      intro i p; rcases t _ p with rfl | u
      · simp
      · exact Or.inr u)
  exact h.hard ((unit_bound (m := 9) (k := 11) h.core.toProblem (List.Subset.refl _)
    c v x le (Nat.le_of_eq h.len) (by
      intro G B K H g sub _ len; exact eight g sub len)).mono (by decide))

theorem Bad.seven {l} (a : l.1 ∈ L) (lo : 2 ≤ freq F l) :
    Prove F (add (flip l) A) 8 := by
  have := freq_add F l
  have := h.len
  exact four_seven (h.core.toProblem.set a) drop_sub (by rw [List.length_erase_of_mem a,h.dim])
    (by omega)

private theorem Bad.max {l} (a : l.1 ∈ L) (lo : 2 ≤ freq F (flip l)) : freq F l ≤ 4 := by
  apply Nat.le_of_not_gt
  intro high
  have := freq_add F l
  have := h.len
  have t := h.seven (l := flip l) a lo
  rw [flip_flip] at t
  exact h.hard (split t (by_clauses 4 (h.core.toProblem.set a).toState drop_sub (by omega)) (by decide))

theorem Bad.binary_unit {l C} (a : l.1 ∈ L) (c : C ∈ F) (p : C l)
    (w : (vars C L).length ≤ 2) (lo : 2 ≤ freq F (flip l)) :
    Prove F (add l A) 6 := by
  obtain ⟨v,_,bad⟩ := h.core.live C c
  have d := shrink_vars (lit_mem a p) h.core.nd
  have := freq_add F (flip l)
  have := h.len
  exact unit_bound (m := 7) (k := 5) (h.core.toProblem.unset a) drop_sub
    (in_drop.mpr ⟨c,(h.core.live C c).opposite p⟩) v bad (by omega) (by omega)
    (by rw [List.length_erase_of_mem a,h.dim]; exact three_six)

/-- A cheap singular elimination leaves eight clauses. A more expensive
one forces a fourfold literal in a binary, with a cheap split instead. -/
theorem Bad.full : Full F L := by
  apply byContradiction
  intro no
  obtain ⟨l,k,C,c,a,b,_,_,q,one,two,le,bin⟩ := h.core.singular_pivot h.sat h.unit no
  have u := h.max b two
  have := h.len
  by_cases cheap : freq F (flip l) ≤ 2
  · have z := h.core.elim_cost (l := flip l) (k := 11) a (by rwa [flip_flip]) (by
      intro G g e; exact eight g.toProblem (List.Subset.refl _) (by omega))
    exact h.hard (z.mono (by omega))
  have := degree_eq F l
  have w : (vars C L).length ≤ 2 :=
    width_le (R := [l.1,k.1]) h.core.free h.core.nd (by
      intro i p
      rcases bin (by omega) _ p with rfl | rfl | z
      · simp
      · simp
      · exact Or.inr z)
  have := freq_add F k
  exact h.hard (split (h.binary_unit b c q w two)
    (by_clauses 5 (h.core.toProblem.set b).toState drop_sub (by omega)) (by decide))

theorem Bad.limit {l} (a : l.1 ∈ L) : freq F l ≤ 4 := h.max a (h.full _ a)

theorem Bad.degree (i) (a : i ∈ L) : Small.degree F i ≤ 6 := by
  have high {l} (b : l.1 ∈ L) (x : 4 ≤ freq F l) (y : 3 ≤ freq F (flip l)) : False := by
    have := h.len
    have := freq_add F l
    have := freq_add F (flip l)
    exact h.hard (split (by_clauses 6 (h.core.toProblem.unset b).toState drop_sub (by omega))
      (by_clauses 5 (h.core.toProblem.set b).toState drop_sub (by omega)) (by decide))
  have u := h.limit (l := (i,true)) a
  have v := h.limit (l := (i,false)) a
  unfold Small.degree
  by_cases x : 4 ≤ freq F (i,true)
  · by_cases y : 3 ≤ freq F (i,false)
    · exact False.elim (high a x y)
    omega
  by_cases y : 4 ≤ freq F (i,false)
  · by_cases z : 3 ≤ freq F (i,true)
    · exact False.elim (high a y z)
    omega
  omega

theorem Bad.child {l} (a : l.1 ∈ L) (few : freq F l ≤ 3) :
    Core (dropLit F l) (add (flip l) A) (L.erase l.1) := by
  apply h.core.restrict h.sat a
  intro i m _
  have := h.full (i,true) m
  have := h.full (i,false) m
  unfold Small.degree; omega

theorem Bad.six {l} (a : l.1 ∈ L) (e : freq F l = 3)
    (hard : ¬ Prove F (add (flip l) A) 6) :
    Six.Hard (dropLit F l) (add (flip l) A) (L.erase l.1) := by
  have := freq_add F l
  have := h.len
  exact ⟨h.child a (by omega),by rw [List.length_erase_of_mem a,h.dim],by omega,
    fun p => hard (in_larger p drop_sub)⟩

theorem Bad.three {i} (a : i ∈ L) (p : freq F (i,true) = 3) (q : freq F (i,false) = 3) :
    ∃ b, Six.Hard (dropLit F (i,b)) (add (i,!b) A) (L.erase i) := by
  by_cases cheap : Prove F (add (i,false) A) 6
  · exact ⟨false,h.six a q (fun z => h.hard (z.split cheap))⟩
  exact ⟨true,h.six a p cheap⟩

/-- Setting a fourfold literal true leaves five clauses. They would
cost four steps if all four remaining variables were still active. -/
theorem Bad.four {l} (a : l.1 ∈ L) (e : freq F l = 4) :
    ∃ j ∈ L, j ≠ l.1 ∧ Small.degree F j = 4 ∧
      ∀ C ∈ F, C l ↔ C (j,true) ∨ C (j,false) := by
  have := freq_add F l
  have := h.len
  have ex : ∃ j ∈ L.erase l.1, ¬ Uses (dropLit F l) j := by
    apply byContradiction
    intro no
    have z : Core (dropLit F l) (add (flip l) A) (L.erase l.1) :=
      ⟨h.core.toProblem.set a,h.sat l a,fun i m => byContradiction fun n => no ⟨i,m,n⟩⟩
    have eq : (L.erase l.1).length = 4 := by rw [List.length_erase_of_mem a,h.dim]
    have t := z.one (by omega)
    rw [eq] at t
    have u := h.seven (l := flip l) a (h.full _ a)
    rw [flip_flip] at u
    exact h.hard (split u (in_larger t drop_sub) (by decide))
  obtain ⟨j,m,n⟩ := ex
  have b := List.mem_of_mem_erase m
  have ne : j ≠ l.1 := by rintro rfl; exact h.core.nd.not_mem_erase m
  have sub (t) (C) (c : C ∈ F) (p : C (j,t)) : C l :=
    byContradiction fun v => n ⟨_,in_drop.mpr ⟨c,v⟩,t,p⟩
  have u := h.core.shared_degree (l := (j,true)) h.sat b a ne (sub true)
  have lo : 4 ≤ Small.degree F j := Nat.add_le_add (h.full (j,true) b) (h.full (j,false) b)
  have eq : Small.degree F j = 4 := by change Small.degree F j ≤ _ at u; omega
  exact ⟨j,b,ne,eq,fun C c =>
    ⟨h.core.contains_unique (l := (j,true)) h.sat b a ne (sub true)
      (eq.trans e.symm) C c,fun d => d.elim (sub true C c) (sub false C c)⟩⟩

end Beavers.Small.Nine
