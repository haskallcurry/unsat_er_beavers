import Beavers.Structure

/-! A four-variable, six-clause core requiring seven steps has only
binary and four-variable clauses. -/
namespace Beavers.Small
open Classical

private theorem two_units {F A l} (s : State F A) (no : ¬ HasUnit F A) (f : Free A l)
    (len : (dropLit F l).length ≤ 2) {C} (c : C ∈ dropLit F l) :
    Short (add (flip l) A) C := by
  obtain ⟨D,d,E,e,ne,x,y⟩ :=
    pair_short (s.branch f) (no_unit_child no (s.branch f)) len
  by_cases a : C = D
  · exact a.symm ▸ x.2
  by_cases b : C = E
  · exact b.symm ▸ y.2
  have nd : [C,D,E].Nodup := by simp [a,b,ne]
  have := nd.length_le_of_subset
    (show [C,D,E] ⊆ dropLit F l by simp [List.cons_subset,c,d,e])
  simp at this; omega

/-- Four clauses without a unit split into two pairs of units. -/
theorem four_short {F A} (s : State F A) (no : ¬ HasUnit F A) (len : F.length ≤ 4)
    {C} (c : C ∈ F) (v : Live A C) : ∃ j k, Below C (add k (add j A)) := by
  obtain ⟨l,f,x,y⟩ := balanced s len no
  have := x.drop
  have := y.drop
  by_cases p : C l
  · exact ⟨_,two_units s no (free_flip f) (by omega) (in_drop.mpr ⟨c,v.opposite p⟩)⟩
  exact ⟨_,two_units s no f (by omega) (in_drop.mpr ⟨c,p⟩)⟩

theorem Core.contains_unless {F A L C i} (s : Core F A L) (a : i ∈ L)
    (w : (vars C L).length + 1 = L.length) (m : i ∉ vars C L) {j}
    (b : j ∈ L) (ne : j ≠ i) : j ∈ vars C L := by
  apply byContradiction
  intro no
  have sub : vars C L ⊆ (L.erase i).erase j := by
    intro k t
    rw [List.mem_erase_of_ne (show k ≠ j by rintro rfl; contradiction),
        List.mem_erase_of_ne (show k ≠ i by rintro rfl; contradiction)]
    exact (mem_vars.mp t).1
  have z := (s.nd.sublist List.filter_sublist).length_le_of_subset sub
  change (vars C L).length ≤ _ at z
  rw [List.length_erase_of_mem ((List.mem_erase_of_ne ne).mpr b),List.length_erase_of_mem a] at z
  have := List.length_pos_of_mem ((List.mem_erase_of_ne ne).mpr b)
  rw [List.length_erase_of_mem a] at this
  omega

namespace Six

structure Hard (F A L) : Prop where
  core : Core F A L
  dim : L.length = 4
  len : F.length = 6
  hard : ¬ Prove F A 6

variable {F A L} (h : Hard F A L)
include h

theorem Hard.regular (l : Lit) (a : l.1 ∈ L) : freq F l = 2 :=
  h.core.six_regular (Nat.le_of_eq h.len) h.hard l a

theorem Hard.no_unit : ¬ HasUnit F A :=
  fun u => h.hard (unit_cap (m := 5) h.core.toState (List.Subset.refl _) u (Nat.le_of_eq h.len))

theorem Hard.len_drop {l} (a : l.1 ∈ L) : (dropLit F l).length = 4 := by
  have := freq_add F l
  rw [h.regular l a,h.len] at this
  omega

theorem Hard.sat : Saturated F A L := by
  intro l a G g z
  rw [h.len_drop a]
  apply Nat.le_of_not_gt
  intro lt
  exact h.hard (split (by_clauses 4 (h.core.toProblem.unset a).toState drop_sub
    (Nat.le_of_eq (h.len_drop (l := flip l) a)))
    (by_clauses 3 z (List.Subset.trans g drop_sub) (by omega)) (by decide))

/-- If a ternary omits a pivot, both four-clause restrictions contain
that ternary. Each therefore has a unit, from an original binary. -/
private theorem Hard.mate {C l} (a : l.1 ∈ L) (c : C ∈ F)
    (w : (vars C L).length = 3) (m : l.1 ∉ vars C L) :
    ∃ D ∈ F, C ≠ D ∧ D l ∧ ∃ k, k.1 ∈ L ∧ k.1 ≠ l.1 ∧ D k ∧ Below D (add k (add l A)) := by
  have b := h.core.toProblem.unset a
  have len := h.len_drop (l := flip l) a
  have n : ¬ C (flip l) := fun p => m (lit_mem (l := flip l) a p)
  have f : Free A (flip l) := ⟨h.core.free _ a _,h.core.free _ a _⟩
  have v := (h.core.live C c).branch f n
  rw [flip_flip] at v
  have sh : HasUnit (dropLit F (flip l)) (add l A) := by
    apply byContradiction
    intro no
    obtain ⟨j,k,t⟩ := four_short b.toState no (Nat.le_of_eq len) (in_drop.mpr ⟨c,n⟩) v
    have le : (vars C L).length ≤ [k.1,j.1].length := width_le h.core.free h.core.nd (by
      intro r u
      rcases t r u with rfl | rfl | rfl | p
      · simp
      · simp
      · exact False.elim (m (lit_mem a u))
      · exact Or.inr p)
    simp [w] at le
  obtain ⟨D,d,_,t⟩ := sh
  have mem := drop_sub d
  have p := new_short t (fun q => h.no_unit ⟨D,mem,h.core.live _ mem,q⟩)
  have ne : C ≠ D := by rintro rfl; exact m (lit_mem a p)
  obtain ⟨j,t⟩ := t
  have le : (vars D L).length ≤ [j.1,l.1].length := width_le h.core.free h.core.nd (by
    intro k u
    rcases t _ u with rfl | rfl | v
    · simp
    · simp
    · exact Or.inr v)
  exact ⟨D,mem,ne,p,h.core.binary_other h.no_unit a mem p le⟩

private theorem Hard.misses_mate {C D E l k} (a : l.1 ∈ L) (b : k.1 ∈ L) (ne : k.1 ≠ l.1)
    (c : C ∈ F) (d : D ∈ F) (e : E ∈ F) (cd : C ≠ D) (p : E l) (q : E k)
    (t : Below E (add k (add l A))) (w : (vars C L).length = 3)
    (m : l.1 ∉ vars C L) (u : l.1 ∉ vars D L) :
    C (flip k) ∧ k.1 ∉ vars D L := by
  have omits {X} (x : X ∈ F) (om : l.1 ∉ vars X L) : ¬ X k := by
    intro r
    have ex : E ≠ X := by rintro rfl; exact om (lit_mem a p)
    have z := h.core.companion h.sat a e x ex p
      (l := k) t.swap r
    exact om (lit_mem (l := flip l) a z)
  have cm := h.core.contains_unless a (by rw [w,h.dim]) m b ne
  have ck : C (flip k) := by
    have o := omits c m
    have y := (mem_vars.mp cm).2
    obtain ⟨i,r⟩ := k
    cases r <;> simp [flip] at y o ⊢ <;> grind
  refine ⟨ck,?_⟩
  intro dk
  have dk' : D (flip k) := by
    have o := omits d u
    have y := (mem_vars.mp dk).2
    obtain ⟨i,r⟩ := k
    cases r <;> simp [flip] at y o ⊢ <;> grind
  obtain ⟨Y,y,v,ey⟩ := h.core.second (Nat.le_of_eq (h.regular l a).symm) E
  have r := h.core.companion h.sat b e y ey q t v
  have loss := freq_decrease y v r
  have twice : Repeated (dropLit F l) (flip k) :=
    ⟨C,in_drop.mpr ⟨c,fun z => m (lit_mem a z)⟩,
     D,in_drop.mpr ⟨d,fun z => u (lit_mem a z)⟩,cd,ck,dk'⟩
  have := twice.two
  rw [h.regular (flip k) b] at loss
  omega

/-- A ternary would leave one other clause omitting the same variable.
The two forced binaries exclude two further variables from that clause. -/
theorem Hard.not_three {C} (c : C ∈ F) : (vars C L).length ≠ 3 := by
  intro w
  have ex : ∃ i ∈ L, i ∉ vars C L := by
    apply byContradiction
    intro no
    have sub : L ⊆ vars C L := fun i a => byContradiction (fun n => no ⟨i,a,n⟩)
    have := h.core.nd.length_le_of_subset sub
    rw [h.dim,w] at this; contradiction
  obtain ⟨i,a,m⟩ := ex
  have other : ∃ D ∈ F, C ≠ D ∧ i ∉ vars D L := by
    let T := dropLit (dropLit F (i,true)) (i,false)
    have size : 2 ≤ T.length := by
      have := freq_add (dropLit F (i,true)) (i,false)
      have := freq_drop (F := F) (l := (i,true)) (j := (i,false))
      have := h.regular (i,false) a
      have := h.len_drop (l := (i,true)) a
      unfold T; omega
    apply byContradiction
    intro no
    have sub : T ⊆ [C] := by
      intro D d
      have u := in_drop.mp d
      have v := in_drop.mp u.1
      exact List.mem_singleton.mpr (byContradiction fun n => no
        ⟨D,v.1,Ne.symm n,fun r => u.2 ((mem_vars.mp r).2.resolve_left v.2)⟩)
    have le := ((h.core.nodup.sublist List.filter_sublist).sublist List.filter_sublist).length_le_of_subset sub
    change T.length ≤ 1 at le; omega
  obtain ⟨D,d,cd,u⟩ := other
  obtain ⟨E,e,_,p,k,b,ki,q,t⟩ := h.mate (l := (i,true)) a c w m
  obtain ⟨J,j,_,v,l,r,li,y,z⟩ := h.mate (l := (i,false)) a c w m
  obtain ⟨x,dm⟩ := h.misses_mate a b ki c d e cd p q t w m u
  obtain ⟨g,dn⟩ := h.misses_mate a r li c d j cd v y z w m u
  have kl : l.1 ≠ k.1 := by
    apply ne_of_flip
    · rintro rfl
      have unit : Prove F (add l A) 1 :=
        (Prove.leaf (k := 0) e t.swap).split (Prove.leaf (k := 0) j z.swap)
      exact h.hard (split unit (by_clauses 4 (h.core.toProblem.set r).toState
        drop_sub (Nat.le_of_eq (h.len_drop r))) (by decide))
    · rintro rfl
      exact (h.core.live C c).opposite x g
  have bm := (List.mem_erase_of_ne ki).mpr b
  have rm := (List.mem_erase_of_ne kl).mpr ((List.mem_erase_of_ne li).mpr r)
  have sub : vars D L ⊆ ((L.erase i).erase k.1).erase l.1 := by
    intro s f
    rw [List.mem_erase_of_ne (show s ≠ l.1 by rintro rfl; contradiction),
        List.mem_erase_of_ne (show s ≠ k.1 by rintro rfl; contradiction),
        List.mem_erase_of_ne (show s ≠ i by rintro rfl; contradiction)]
    exact (mem_vars.mp f).1
  have le := (h.core.nd.sublist List.filter_sublist).length_le_of_subset sub
  change (vars D L).length ≤ _ at le
  rw [List.length_erase_of_mem rm,List.length_erase_of_mem bm,List.length_erase_of_mem a,h.dim] at le
  have := h.core.width h.no_unit d
  omega

open FourSeven

theorem Hard.four_binaries : 4 ≤ (binaries F L).length := by
  have min (G : CNF) (g : G ⊆ F) :
      4 * G.length ≤ (L.map (degree G)).sum + 2 * (binaries G L).length := by
    induction G with
    | nil => simp
    | cons C G ih =>
      have t := ih (List.cons_subset.mp g).2
      have c := (List.cons_subset.mp g).1
      have r := Eight.incidence C G L
      have := h.not_three c
      have := h.core.width h.no_unit c
      rw [List.length_cons]
      by_cases sh : (vars C L).length ≤ 2 <;>
        simp only [FourSeven.binaries,List.filter_cons,sh,decide_true,decide_false,
          Bool.false_eq_true,↓reduceIte,List.length_cons] at t ⊢ <;> omega
  have z := Eight.sum_bound (L := L) (f := degree F) (m := 4) (by
    intro i a
    unfold degree
    rw [h.regular _ a,h.regular _ a]; decide)
  have := min _ (List.Subset.refl _)
  rw [h.len] at this
  rw [h.dim] at z
  omega

end Six
end Beavers.Small
