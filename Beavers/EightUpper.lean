import Beavers.EightDegree

namespace Beavers.Small
open Classical

/-- Under the fixed assignment, a minimal input has no clause subsumed
by another one. -/
theorem Core.irredundant {F A L C D} (s : Core F A L) (c : C ∈ F) (d : D ∈ F)
    (sub : ∀ x, C x → A x ∨ D x) : C = D := by
  apply byContradiction
  intro ne
  let T := F.filter fun X => decide (X ≠ D)
  have z : State T A := by
    refine ⟨s.valid,fun v q m => s.cover v q ?_⟩
    intro X a
    by_cases h : X = D
    · subst X
      obtain ⟨x,p,t⟩ := m C (List.mem_filter.mpr ⟨c,decide_eq_true ne⟩)
      exact ⟨x,(sub x p).resolve_left (fun u => q ⟨x,u,t⟩),t⟩
    exact m X (List.mem_filter.mpr ⟨a,decide_eq_true h⟩)
  have eq : T = F := List.filter_sublist.eq_of_length_le (s.minimal T List.filter_sublist.subset z)
  have a : D ∈ T := by rw [eq]; exact d
  simp [T] at a

namespace Eight
open FourSeven

variable {F A L} (h : Bad F A L)
include h

private theorem Bad.short {l C} (a : l.1 ∈ L) (c : C ∈ F) (p : C l)
    (w : (vars C L).length ≤ 2) : Short (add l A) C := by
  have v := h.core.live C c
  have m : C ∈ dropLit F (flip l) := in_drop.mpr ⟨c,v.opposite p⟩
  have y : l.1 ∈ vars C L := by
    refine mem_vars.mpr ⟨a,?_⟩
    obtain ⟨i,b⟩ := l
    cases b <;> simp [p]
  have := shrink_vars y h.core.nd
  apply short_one (h.core.toProblem.unset a) m _ (by omega)
  obtain ⟨v,u,g⟩ := v
  refine ⟨v,?_,g⟩
  rintro ⟨j,rfl | t,q⟩
  · exact g ⟨_,p,q⟩
  · exact u ⟨_,t,q⟩

private theorem Bad.second {l} (a : l.1 ∈ L) (C : Clause) :
    ∃ D ∈ F, D l ∧ C ≠ D := by
  apply byContradiction
  intro no
  have sub : (F.filter fun D => decide (D l)) ⊆ [C] := by
    intro D d
    obtain ⟨m,t⟩ := List.mem_filter.mp d
    exact List.mem_singleton.mpr (byContradiction fun n => no ⟨D,m,of_decide_eq_true t,Ne.symm n⟩)
  have u : freq F l ≤ 1 := (h.core.nodup.sublist List.filter_sublist).length_le_of_subset sub
  have := h.regular l a
  omega

/-- If C is the binary clause l ∨ k, its companion D containing l must
contain ¬k. Otherwise assigning k false makes D redundant. D needs a
third variable, since the two opposite binaries would resolve to a unit. -/
theorem Bad.binary {l} (a : l.1 ∈ L) (hit : Occurs (binaries F L) l) :
    freq (binaries F L) l ≤ 1 ∧ Prove F (add (flip l) A) 5 := by
  obtain ⟨C,c,p⟩ := hit
  obtain ⟨m,u⟩ := List.mem_filter.mp c
  obtain ⟨k,b⟩ := h.short a m p (of_decide_eq_true u)
  have kp : C k := byContradiction fun n =>
    h.unit ⟨C,m,h.core.live C m,l,fun x t => (b x t).resolve_left (by rintro rfl; contradiction)⟩
  have kn : ¬ add l A k := fun n =>
    h.unit ⟨C,m,h.core.live C m,l,fun x t => (b x t).elim (fun e => e.symm ▸ n) id⟩
  have km := (h.core.scope C m k kp).resolve_left (fun t => kn (Or.inr t))
  have ne : k.1 ≠ l.1 := ne_of_flip (fun e => kn (Or.inl e))
    (by rintro rfl; exact (h.core.live C m).opposite p kp)
  obtain ⟨D,d,q,cd⟩ := h.second (l := l) a C
  have dk : D (flip k) := by
    apply byContradiction
    intro no
    have z := h.child (l := flip k) km
    rw [flip_flip] at z
    apply cd
    apply z.irredundant (in_drop.mpr ⟨m,(h.core.live C m).opposite kp⟩) (in_drop.mpr ⟨d,no⟩)
    intro x t
    rcases b x t with rfl | rfl | v
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr q
    · exact Or.inl (Or.inr v)
  have len := h.len
  have two := h.regular l a
  have size := freq_add F l
  have notShort : ¬ Below D (add (flip k) (add l A)) := by
    intro r
    have z := split (k := 0) (j := 0) (t := 1) (Prove.leaf m b) (Prove.leaf d r) (by decide)
    have right := by_clauses 6 (h.child a).toState drop_sub (by omega)
    exact h.hard (split z right (by decide))
  constructor
  · have wide : 2 < (vars D L).length := by
      apply Nat.lt_of_not_ge
      intro w
      obtain ⟨i,t⟩ := h.short a d q w
      have eq := (t (flip k) dk).resolve_right (by
        rintro (e | v)
        · have t := congrArg Prod.fst e; exact ne t
        · exact h.core.free _ km _ v)
      exact notShort (by rwa [eq])
    apply Nat.le_of_not_gt
    intro many
    have eq : (binaries F L).filter (fun X => decide (X l)) =
        F.filter (fun X => decide (X l)) :=
      (List.filter_sublist.filter _).eq_of_length_le (show freq F l ≤ freq (binaries F L) l by omega)
    have y : D ∈ (binaries F L).filter (fun X => decide (X l)) := by
      rw [eq]; simp [d,q]
    have := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp y).1).2
    omega
  obtain ⟨j,r,n⟩ : ∃ j, D j ∧ ¬ add (flip k) (add l A) j :=
    byContradiction fun no => notShort (fun j r => byContradiction fun t => no ⟨j,r,t⟩)
  have jm := (h.core.scope D d j r).resolve_left (fun t => n (Or.inr (Or.inr t)))
  have jl : j.1 ≠ l.1 := ne_of_flip (fun e => n (Or.inr (Or.inl e)))
    (by rintro rfl; exact (h.core.live D d).opposite q r)
  have jk : j.1 ≠ k.1 := ne_of_flip
    (by rintro rfl; exact (h.core.live D d).opposite r dk) (fun e => n (Or.inl e))
  have z := h.child (l := l) a
  have mem := (List.mem_erase_of_ne ne).mpr km
  have one : freq (dropLit F l) k = 1 := by
    have := freq_decrease m p kp
    have := h.regular k km
    have := occurs_iff.mp (z.occurs (l := k) mem)
    omega
  have opp : freq (dropLit F l) (flip k) = 1 := by
    have := freq_decrease d q dk
    have := h.regular (flip k) km
    have := occurs_iff.mp (z.occurs (l := flip k) mem)
    omega
  obtain ⟨E,e,t⟩ := z.occurs (l := flip k) mem
  have v := z.elim mem e t opp
  have loss := freq_decrease d q r
  have := h.regular j jm
  have := elim_once e t opp one j
  have := freq_add (dropLit F l) (flip k)
  have x := v.five (l := j) ((List.mem_erase_of_ne jk).mpr ((List.mem_erase_of_ne jl).mpr jm))
    (by simp only [eliminate,List.length_map]; omega) (by omega)
  exact in_larger ((by_elim e t x).mono (by omega)) drop_sub

theorem Bad.impossible : False := by
  have limit (i) (a : i ∈ L) : mass F L i ≤ 9 := by
    unfold mass
    rw [h.regular _ a,h.regular _ a]
    by_cases x : Occurs (binaries F L) (i,true)
    · obtain ⟨le,t⟩ := h.binary a x
      by_cases y : Occurs (binaries F L) (i,false)
      · exact False.elim (h.hard (((h.binary a y).2.split t).mono (by decide)))
      rw [occurs_iff] at y
      omega
    rw [occurs_iff] at x
    by_cases y : Occurs (binaries F L) (i,false)
    · have := (h.binary a y).1; omega
    rw [occurs_iff] at y
    omega
  have maxSum (R : List Nat) (sub : R ⊆ L) : (R.map (mass F L)).sum ≤ 9*R.length := by
    induction R with
    | nil => simp
    | cons i R ih =>
      have := ih (List.cons_subset.mp sub).2
      have := limit i (List.cons_subset.mp sub).1
      rw [List.map_cons,List.sum_cons,List.length_cons]; omega
  have a := maxSum L (List.Subset.refl _)
  have b := minimum F L (fun _ c => h.width c)
  rw [h.dim] at a
  rw [h.len] at b
  omega

end Eight

theorem five_eight_core {F A L} (s : Core F A L) (e : L.length = 5) (m : F.length = 8) :
    Prove F A 11 := by
  obtain ⟨G,g,t,l,w⟩ := s.saturate
  exact w.prove (byContradiction fun h => Eight.Bad.impossible ⟨g,t,e,l.trans m,h⟩)

theorem eight {F A L H} (s : Problem F A L) (sub : F ⊆ H) (len : F.length ≤ 8) :
    Prove H A 11 := by
  obtain ⟨G,K,g,le,_,_,z⟩ := s.core
  have gh := List.Subset.trans g sub
  by_cases sm : G.length ≤ 7
  · exact (seven z.toState gh sm).mono (by decide)
  by_cases few : K.length ≤ 4
  · obtain ⟨b,u⟩ := z.toProblem.renumber
    have d : Bounded (G.map (renum K)) 4 := fun i m => Nat.lt_of_lt_of_le (b i m) few
    exact z.toProblem.pull gh (Near.four_of_length d u (by rw [List.length_map]; omega))
  by_cases five : K.length = 5
  · exact in_larger (five_eight_core z five (by omega)) gh
  have := z.tarsi
  by_cases one : G.length = K.length+1
  · exact (in_larger (z.one one) gh).mono (by omega)
  exact (in_larger (z.two (by omega)) gh).mono (by omega)

/-- Clause bounds available before the finite cover checks. -/
def clauseCost (m : Nat) := if m = 7 then 9 else if m = 8 then 11 else cap m

theorem clauseCost_ok {F A L H m} (s : Problem F A L) (sub : F ⊆ H) (l : F.length ≤ m) :
    Prove H A (clauseCost m) := by
  unfold clauseCost
  split
  · subst m; exact seven s.toState sub l
  split
  · subst m; exact eight s sub l
  · exact by_clauses m s.toState sub l

end Beavers.Small
