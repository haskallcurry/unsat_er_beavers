import Beavers.Saturation

/-! A minimal unsatisfiable formula with n active variables has at least
n+1 clauses (Tarsi's lemma). Splitting a variable of minimum degree in
a saturated formula preserves every other variable on both sides. -/
namespace Beavers.Small
open Classical

noncomputable def degree (F : CNF) (i : Nat) := freq F (i,true) + freq F (i,false)

theorem degree_pos {F i} : 0 < degree F i ↔ Uses F i := by
  constructor
  · intro h
    unfold degree at h
    by_cases x : 0 < freq F (i,true)
    · obtain ⟨C,c,t⟩ := occurs_iff.mpr x
      exact ⟨C,c,true,t⟩
    obtain ⟨C,c,t⟩ := occurs_iff.mpr (show 0 < freq F (i,false) by omega)
    exact ⟨C,c,false,t⟩
  · rintro ⟨C,c,b,t⟩
    have := occurs_iff.mp (show Occurs F (i,b) from ⟨C,c,t⟩)
    unfold degree; cases b <;> omega

theorem degree_drop {F A} (live : ∀ C ∈ F, Live A C) (l i) :
    degree F i ≤ degree (dropLit F l) i + freq F l := by
  induction F with
  | nil => simp [degree,freq,dropLit]
  | cons C F ih =>
    have t := ih (fun D d => live D (List.mem_cons_of_mem _ d))
    by_cases p : C l
    · have h : C (i,true) → ¬ C (i,false) :=
        fun q => (live C List.mem_cons_self).opposite q
      by_cases a : C (i,true) <;> by_cases b : C (i,false) <;>
        simp [degree,freq,dropLit,p,a,b] at t h ⊢ <;> omega
    · by_cases a : C (i,true) <;> by_cases b : C (i,false) <;>
        simp [degree,freq,dropLit,p,a,b] at t ⊢ <;> omega

theorem Core.restrict {F A L l} (s : Core F A L) (sat : Saturated F A L)
    (a : l.1 ∈ L) (hi : ∀ i ∈ L, i ≠ l.1 → freq F l < degree F i) :
    Core (dropLit F l) (add (flip l) A) (L.erase l.1) := by
  refine ⟨s.toProblem.set a,sat l a,?_⟩
  intro i m
  have ne : i ≠ l.1 := by rintro rfl; exact s.nd.not_mem_erase m
  have := hi i (List.mem_of_mem_erase m) ne
  have := degree_drop s.live l i
  exact degree_pos.mp (by omega)

theorem Core.split_min {F A L} (s : Core F A L) (sat : Saturated F A L)
    (len : 0 < L.length) :
    ∃ i ∈ L, ∀ b, Core (dropLit F (i,b)) (add (i,!b) A) (L.erase i) := by
  have least (T : List Nat) (t : 0 < T.length) :
      ∃ i ∈ T, ∀ j ∈ T, degree F i ≤ degree F j := by
    induction T with
    | nil => contradiction
    | cons i T ih =>
      by_cases pos : 0 < T.length
      · obtain ⟨j,a,h⟩ := ih pos
        by_cases le : degree F i ≤ degree F j
        · refine ⟨i,List.mem_cons_self,?_⟩
          intro k m
          rcases List.mem_cons.mp m with rfl | m
          · exact Nat.le_refl _
          · exact Nat.le_trans le (h k m)
        · refine ⟨j,List.mem_cons_of_mem _ a,?_⟩
          intro k m
          rcases List.mem_cons.mp m with rfl | m
          · omega
          · exact h k m
      · have : T = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [this]
  obtain ⟨i,a,h⟩ := least L len
  refine ⟨i,a,fun b => s.restrict (l := (i,b)) sat a ?_⟩
  intro j u _
  have lt := h j u
  have := occurs_iff.mp (s.occurs (l := (i,true)) a)
  have := occurs_iff.mp (s.occurs (l := (i,false)) a)
  unfold degree at lt ⊢
  cases b <;> omega

theorem Core.tarsi {F A L} (s : Core F A L) : L.length < F.length := by
  induction L using (measure (fun T : List Nat => T.length)).wf.induction generalizing F A with
  | h L ih =>
    by_cases pos : 0 < L.length
    · obtain ⟨G,g,t,e,_⟩ := s.saturate
      obtain ⟨i,a,h⟩ := g.split_min t pos
      have l := List.length_erase_of_mem a
      have r := ih _ (by change (L.erase i).length < L.length; omega) (h true)
      have := occurs_iff.mp (g.occurs (l := (i,true)) a)
      have := freq_add G (i,true)
      omega
    · have := s.toState.pos
      omega

theorem Core.pivot {F A L} (s : Core F A L) (sat : Saturated F A L)
    (len : 0 < L.length) :
    ∃ i ∈ L, ∀ b, Core (dropLit F (i,b)) (add (i,!b) A) (L.erase i) ∧
      0 < freq F (i,b) ∧ freq F (i,b) + L.length ≤ F.length := by
  obtain ⟨i,a,h⟩ := s.split_min sat len
  refine ⟨i,a,fun b => ⟨h b,occurs_iff.mp (s.occurs a),?_⟩⟩
  have := (h b).tarsi
  have := List.length_erase_of_mem a
  have := freq_add F (i,b)
  omega

end Beavers.Small
