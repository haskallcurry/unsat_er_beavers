import Beavers.Volume

/-! An exact cover of the assignment cube remains an exact cover on
each side of every split. In deficiency one it has a variable in
every clause. -/
namespace Beavers.Small
open Classical

private theorem volume_erase {F : CNF} {C} (c : C ∈ F) (L) :
    volume (F.erase C) L < volume F L := by
  induction F with
  | nil => contradiction
  | cons D F ih =>
    rw [volume_cons]
    by_cases h : D = C
    · subst D
      rw [List.erase_cons_head]
      exact Nat.lt_add_of_pos_left (Nat.two_pow_pos _)
    rw [List.erase_cons_tail (by simp [h]),volume_cons]
    exact Nat.add_lt_add_left (ih ((List.mem_cons.mp c).resolve_left (Ne.symm h))) _

private theorem Problem.tight_minimal {F A L} (s : Problem F A L) (nd : F.Nodup)
    (e : volume F L = 2^L.length) : Minimal F A := by
  intro G g z
  apply nd.length_le_of_subset
  intro C c
  apply byContradiction
  intro no
  have p : Problem (F.erase C) A L :=
    ⟨⟨s.valid,fun v q m => z.cover v q fun D d =>
      m D ((List.mem_erase_of_ne (by rintro rfl; contradiction)).mpr (g d))⟩,
      s.nd,s.free,fun D d => s.scope D (List.erase_subset d)⟩
  have := p.volume_le
  have := volume_erase c L
  omega

theorem Problem.partition_step {F A L l} (s : Problem F A L)
    (e : volume F L = 2^L.length) (a : l.1 ∈ L) :
    volume (dropLit F l) (L.erase l.1) = 2^(L.erase l.1).length := by
  obtain ⟨i,b⟩ := l
  have t := List.perm_cons_erase a
  change L.Perm (i :: L.erase i) at t
  have eq : volume F L = volume F (i :: L.erase i) := by
    unfold volume
    rw [t.length_eq]
    exact congrArg List.sum (List.map_congr_left (by
      intro C _
      have x : (vars C L).length = (vars C (i :: L.erase i)).length :=
        (t.filter _).length_eq
      rw [x]))
  have h := volume_split F i (L.erase i)
  have := (s.step (i := i) a true).volume_le
  have := (s.step (i := i) a false).volume_le
  rw [← eq,e,t.length_eq,List.length_cons,Nat.pow_succ] at h
  change volume (dropLit F (i,b)) (L.erase i) = 2^(L.erase i).length
  cases b <;> omega

theorem Core.partition_sat {F A L} (s : Core F A L) (e : volume F L = 2^L.length) :
    Saturated F A L := by
  intro l a
  exact (s.toProblem.set a).tight_minimal (s.nodup.sublist List.filter_sublist)
    (s.toProblem.partition_step e a)

/-- Contract a variable with a single occurrence in each sign.
Saturation forces these two clauses to agree on all other literals.
The variable common to the contracted cover therefore also occurs
in the discarded clause. -/
theorem Core.partition_root {F A L} (s : Core F A L) (e : volume F L = 2^L.length)
    (one : F.length = L.length+1) (pos : 0 < L.length) :
    ∃ i ∈ L, degree F i = F.length := by
  induction L using (measure (fun T : List Nat => T.length)).wf.induction generalizing F A with
  | h L ih =>
    have sat := s.partition_sat e
    obtain ⟨i,a,x⟩ := s.pivot sat pos
    have := (x true).2
    have := (x false).2
    have lo : freq F (i,false) = 1 := by omega
    by_cases last : L.length = 1
    · exact ⟨i,a,by unfold degree; omega⟩
    have u := List.length_erase_of_mem a
    have size := freq_add F (i,true)
    obtain ⟨j,b,t⟩ := ih _ (by change (L.erase i).length < L.length; omega)
      (x true).1 (s.toProblem.partition_step e a) (by omega) (by omega)
    have ne : j ≠ i := by rintro rfl; exact s.nd.not_mem_erase b
    have m := List.mem_of_mem_erase b
    obtain ⟨D,d,q⟩ := s.occurs (l := (i,false)) a
    have v := in_drop.mpr (show D ∈ F ∧ ¬ D (i,true) from ⟨d,(s.live D d).opposite q⟩)
    have deg (G : CNF) (live : ∀ C ∈ G, Live A C) :
        degree G j + (G.filter fun C => decide (¬ C (j,true) ∧ ¬ C (j,false))).length =
          G.length := by
      induction G with
      | nil => simp [degree,freq]
      | cons C G ha =>
        have r := ha (fun E z => live E (List.mem_cons_of_mem _ z))
        have no : C (j,true) → ¬ C (j,false) := fun p => (live C List.mem_cons_self).opposite p
        by_cases g : C (j,true) <;> by_cases k : C (j,false) <;>
          simp [degree,freq,g,k] at r no ⊢ <;> omega
    have has : D (j,true) ∨ D (j,false) := by
      apply byContradiction
      intro no
      have r := deg (dropLit F (i,true)) (fun C c => s.live C (drop_sub c))
      have miss : D ∈ (dropLit F (i,true)).filter (fun C => decide (¬ C (j,true) ∧ ¬ C (j,false))) :=
        List.mem_filter.mpr ⟨v,decide_eq_true (not_or.mp no)⟩
      have := List.length_pos_of_mem miss
      omega
    obtain ⟨y,p⟩ : ∃ y, D (j,y) := has.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
    have all (C) (c : C ∈ F) (z : C (i,false)) : C (j,y) :=
      (eq_of_once (Nat.le_of_eq lo) d c q z) ▸ p
    have other := s.shared sat a m (Ne.symm ne) all
    obtain ⟨C,c,r⟩ := s.occurs (l := (i,true)) a
    have loss := freq_decrease c r (other C c r)
    have rem := freq_drop (F := F) (l := (i,true)) (j := (j,!y))
    have top := deg F s.live
    refine ⟨j,m,?_⟩
    unfold degree at t top ⊢
    cases y <;> simp only [Bool.not_true,Bool.not_false] at loss rem <;> omega

end Beavers.Small
