import Beavers.Profile

/-! A five-variable, ten-clause problem needing more than fifteen
steps would have both signs of every variable at least twice.
In the absence of binary clauses it would have to be 3-uniform. -/
namespace Beavers.Small.Ten
open Classical FourSeven

structure Bad (F A L) : Prop where
  core : Core F A L
  sat : Saturated F A L
  dim : L.length = 5
  len : F.length = 10
  hard : ¬ Prove F A 15

variable {F A L} (h : Bad F A L)
include h

theorem Bad.unit : ¬ HasUnit F A := by
  intro u
  have t := CoreStep.unit h.core u h.dim h.len (r := 11)
    (fun s a b => profile_ok 4 9 s.toProblem (List.Subset.refl _) a (Nat.le_of_eq b))
  exact h.hard (t.mono (by decide))

theorem Bad.max {l} (a : l.1 ∈ L) (lo : 2 ≤ freq F (flip l)) : freq F l ≤ 5 := by
  apply Nat.le_of_not_gt
  intro high
  have := freq_add F l
  have := freq_add F (flip l)
  have := h.len
  exact h.hard (split (eight (h.core.toProblem.unset a) drop_sub (by omega))
    (by_clauses 4 (h.core.toProblem.set a).toState drop_sub (by omega)) (by decide))

theorem Bad.full : Full F L := by
  apply byContradiction
  intro no
  obtain ⟨l,j,_,_,a,b,_,_,_,one,two,le,_⟩ := h.core.singular_pivot h.sat h.unit no
  have := h.len
  have z := h.core.elim_cost (l := flip l) (k := 11) a (by rwa [flip_flip]) (by
    intro G g e
    exact profile_ok 4 9 g.toProblem (List.Subset.refl _)
      (by simp only [flip,List.length_erase_of_mem a,h.dim]) (by omega))
  have := h.max b two
  rw [degree_eq F l] at le
  exact h.hard (z.mono (by omega))

theorem Bad.restrict {l} (a : l.1 ∈ L) (t : freq F l ≤ 3) :
    Core (dropLit F l) (add (flip l) A) (L.erase l.1) :=
  CoreStep.FullInput.restrict ⟨h.core,h.sat,h.dim,h.len,h.full,h.unit⟩ a t

theorem Bad.side {l i} (a : l.1 ∈ L) (lo : i ≤ freq F l) :
    Prove F (add (flip l) A) (profile 4 (10-i)) := by
  have := freq_add F l
  have := h.len
  exact profile_ok _ _ (h.core.toProblem.set a) drop_sub
    (by rw [List.length_erase_of_mem a,h.dim]) (by omega)

theorem Bad.other {l i} (a : l.1 ∈ L) (lo : i ≤ freq F (flip l)) :
    Prove F (add l A) (profile 4 (10-i)) := by
  have t := h.side (l := flip l) a lo
  rwa [flip_flip] at t

variable (wide : ∀ C ∈ F, 3 ≤ (vars C L).length)
include wide

/-- If four clauses disappear and at most three clauses shorten,
the remaining six cannot require seven steps. A hard six-clause
core needs four binary clauses on the four remaining variables. -/
private theorem Bad.six {l} (a : l.1 ∈ L) (x : freq F l = 4) (y : freq F (flip l) ≤ 3) :
    Prove F (add (flip l) A) 6 := by
  have t := h.core.toProblem.set a
  have dim : (L.erase l.1).length = 4 := by rw [List.length_erase_of_mem a,h.dim]
  have len : (dropLit F l).length = 6 := by have := h.len; have := freq_add F l; omega
  obtain ⟨K,sub,le,s⟩ := Core.project t (h.sat l a)
  by_cases few : K.length ≤ 3
  · obtain ⟨b,u⟩ := s.toProblem.renumber
    have d : Bounded ((dropLit F l).map (renum K)) 3 := fun i m => Nat.lt_of_lt_of_le (b i m) few
    exact s.toProblem.pull drop_sub (Near.one d u (by rw [List.length_map,len]; decide))
  have active (i) (m : i ∈ L.erase l.1) : Uses (dropLit F l) i := by
    apply s.active
    apply byContradiction
    intro n
    have nd := List.nodup_cons.mpr ⟨n,s.nd⟩
    have := nd.length_le_of_subset (List.cons_subset.mpr ⟨m,sub⟩)
    rw [List.length_cons] at this; omega
  apply byContradiction
  intro hard
  have g : Six.Hard (dropLit F l) (add (flip l) A) (L.erase l.1) :=
    ⟨⟨t,h.sat l a,active⟩,dim,len,fun p => hard (in_larger p drop_sub)⟩
  let G := binaries (dropLit F l) (L.erase l.1)
  have small : G ⊆ F.filter fun C => decide (C (flip l)) := by
    intro C c
    obtain ⟨m,r⟩ := List.mem_filter.mp c
    obtain ⟨d,n⟩ := in_drop.mp m
    have w := of_decide_eq_true r
    have big := wide _ d
    have v : l.1 ∈ vars C L := by
      apply byContradiction
      intro no
      rw [width_keep h.core.nd no] at w
      omega
    refine List.mem_filter.mpr ⟨d,decide_eq_true ?_⟩
    have p := (mem_vars.mp v).2
    obtain ⟨i,b⟩ := l
    cases b <;> simp only [flip,Bool.not_false,Bool.not_true] at n p ⊢ <;> grind
  have : G.length ≤ freq F (flip l) :=
    (s.nodup.sublist List.filter_sublist).length_le_of_subset small
  have : 4 ≤ G.length := g.four_binaries
  omega

private theorem Bad.high {l} (a : l.1 ∈ L) (big : 4 ≤ freq F l)
    (deg : 7 ≤ freq F l + freq F (flip l)) : False := by
  by_cases high : 4 ≤ freq F (flip l)
  · exact h.hard (split (h.other a high) (h.side a big) (by decide))
  by_cases four : freq F l = 4
  · exact h.hard (split (h.other (l := l) (i := 3) a (by omega))
      (h.six wide a four (by omega)) (by decide))
  by_cases three : 3 ≤ freq F (flip l)
  · exact h.hard (split (h.other a three) (h.side (l := l) (i := 5) a (by omega)) (by decide))
  have t := (h.core.toProblem.set a).volume_le
  rw [List.length_erase_of_mem a,h.dim] at t
  have u := wide_volume (r := 1) h.core.nd h.dim a wide
  rw [h.len] at u
  omega

theorem Bad.ternary (C) (m : C ∈ F) : (vars C L).length = 3 := by
  have upper := Eight.sum_bound (f := degree F) (L := L) (m := 6) (by
    intro i a
    apply Nat.le_of_not_gt
    intro high
    unfold degree at high
    by_cases x : 4 ≤ freq F (i,true)
    · exact h.high wide a x high
    exact h.high wide (l := (i,false)) a (by omega) (by
      change 7 ≤ freq F (i,false) + freq F (i,true); omega))
  rw [h.dim] at upper
  have lower (G : CNF) (w : ∀ D ∈ G, 3 ≤ (vars D L).length) (c : C ∈ G) :
      3 * G.length + (vars C L).length ≤ (L.map (degree G)).sum + 3 := by
    induction G with
    | nil => contradiction
    | cons D G ih =>
      have t := Eight.incidence D G L
      have u (E) (e : E ∈ G) := w E (List.mem_cons_of_mem _ e)
      rw [List.length_cons]
      rcases List.mem_cons.mp c with rfl | d
      · have := Eight.wide_sum u; omega
      have := ih u d
      have := w D List.mem_cons_self
      omega
  have r := lower F wide m
  rw [h.len] at r
  have := wide C m
  omega

end Beavers.Small.Ten
