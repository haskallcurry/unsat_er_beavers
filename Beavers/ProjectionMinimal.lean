import Beavers.ProjectionCNF

/-! Private assignments for each of the three kinds of clauses. -/
namespace Beavers.Projection
open Classical
noncomputable section

variable {k q : Nat} [NeZero q] {i j : Fin k} {a b : Word k q} {v : Assignment}

theorem select_iff : Sat v (select q i) ↔ ∃ a : Fin q, v (x i a) = true := by
  constructor
  · rintro ⟨l,h,t⟩
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact ⟨_,t⟩
  rintro ⟨a,t⟩
  exact ⟨_,List.mem_map_of_mem (List.mem_finRange a),t⟩

theorem trigger_iff : Sat v (trigger (i,a)) ↔
    ((∀ j, j ≠ i → v (x j (a j)) = true) → v (y i a) = true) := by
  constructor
  · rintro ⟨l,h,t⟩ g
    rcases List.mem_cons.mp h with rfl | m
    · exact t
    obtain ⟨j,r,rfl⟩ := List.mem_map.mp m
    exact False.elim (Bool.noConfusion (t.symm.trans (g j (other_iff.mp r))))
  intro g
  by_cases h : v (y i a) = true
  · exact ⟨_,List.mem_cons_self,h⟩
  apply byContradiction
  intro no
  apply h
  apply g
  intro j u
  cases p : v (x j (a j))
  · exact False.elim (no ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem (other_iff.mpr u)),p⟩)
  rfl

theorem block_iff : Sat v (block a) ↔ ∃ i : Fin k, v (y i a) = false := by
  constructor
  · rintro ⟨l,h,t⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨_,t⟩
  rintro ⟨i,t⟩
  exact ⟨_,List.mem_map_of_mem (List.mem_finRange i),t⟩

theorem unsat (k q) [NeZero q] : Unsat (formula k q) := by
  intro v m
  have one (i : Fin k) := select_iff.mp (m _ (select_mem q i))
  let w : Word k q := fun i => choose (one i)
  obtain ⟨i,t⟩ := block_iff.mp (m _ (block_mem w))
  have z := trigger_iff.mp (m _ (trigger_mem (key_iff.mpr (cut_self i w)))) (by
    intro j ne
    have same : cut i w j = w j := by simp [cut,put,ne]
    rw [same]
    exact choose_spec (one j))
  rw [show y i (cut i w) = y i w by simp] at z
  exact Bool.noConfusion (t.symm.trans z)

/-- Select precisely the symbols of w and set each indicator truthfully. -/
def point (w : Word k q) : Assignment :=
  row (fun j t => decide (w j = t)) (fun j u => decide (cut j w = u))

theorem point_select (w : Word k q) (i : Fin k) : Sat (point w) (select q i) :=
  select_iff.mpr ⟨w i,by simp [point]⟩

theorem point_trigger (w : Word k q) (i : Fin k) (u : Word k q) :
    Sat (point w) (trigger (i,u)) := by
  rw [trigger_iff]
  simp [point,cut_iff]

theorem point_block (hk : 2 ≤ k) (ne : a ≠ b) : Sat (point a) (block b) := by
  obtain ⟨j,d⟩ := different ne
  obtain ⟨i,u⟩ := second hk j
  exact block_iff.mpr ⟨i,by simp [point,disagree d u]⟩

theorem point_only (hk : 2 ≤ k) {C} (c : C ∈ formula k q) (no : ¬ Sat (point a) C) :
    C = block a := by
  rcases cases_formula c with ⟨i,rfl⟩ | ⟨⟨j,w⟩,_,rfl⟩ | ⟨w,rfl⟩
  · exact False.elim (no (point_select _ _))
  · exact False.elim (no (point_trigger _ _ _))
  have e : a = w := byContradiction fun h => no (point_block hk h)
  rw [e]

/-- Leave one position empty. Only its own indicators can be forced. -/
def gap (q : Nat) [NeZero q] (i : Fin k) : Assignment :=
  row (q := q) (fun j _ => decide (j ≠ i)) (fun j _ => decide (j = i))

theorem gap_select (q : Nat) [NeZero q] (ne : i ≠ j) : Sat (gap q i) (select q j) :=
  select_iff.mpr ⟨0,by simp [gap,Ne.symm ne]⟩

theorem gap_trigger (i j : Fin k) (a : Word k q) : Sat (gap q i) (trigger (j,a)) := by
  rw [trigger_iff]
  by_cases h : i = j
  · simp [gap,h]
  intro t
  have := t i h
  simp [gap] at this

theorem gap_block (hk : 2 ≤ k) (i : Fin k) (a : Word k q) : Sat (gap q i) (block a) := by
  obtain ⟨j,d⟩ := second hk i
  exact block_iff.mpr ⟨j,by simp [gap,d]⟩

/-- Select the given word but disable all indicators at one position. -/
def fault (p : Key k q) : Assignment :=
  row (q := q) (fun j t => decide (p.2 j = t)) (fun j _ => decide (j ≠ p.1))

theorem fault_select (p : Key k q) (i : Fin k) : Sat (fault p) (select q i) :=
  select_iff.mpr ⟨p.2 i,by simp [fault]⟩

theorem fault_block (p : Key k q) (a : Word k q) : Sat (fault p) (block a) :=
  block_iff.mpr ⟨p.1,by simp [fault]⟩

theorem fault_trigger {p s : Key k q} (u : p ∈ keys k q) (w : s ∈ keys k q) (ne : p ≠ s) :
    Sat (fault p) (trigger s) := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := s
  rw [trigger_iff]
  intro h
  simp only [fault,row_x,decide_eq_true_eq] at h
  simp only [fault,row_y,decide_eq_true_eq]
  intro eq
  subst j
  have t := cut_iff.mpr h
  rw [(cut_id _ _).mpr (key_iff.mp u),(cut_id _ _).mpr (key_iff.mp w)] at t
  exact ne (by rw [t])

theorem eligible (q : Nat) [NeZero q] (hk : 2 ≤ k) :
    Eligible (variables k q) (count k q) (formula k q) := by
  let W := (List.finRange k).map (gap q) ++ (keys k q).map fault ++ (words k q).map point
  have len : W.length = count k q := by simp [W,count,Nat.add_assoc]
  apply Eligible.of_packing (W := W) (bounded _ _) (fun _ p => active _ p)
    (formula_size _ _) (unsat _ _) _ len
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_append.mpr ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩,
    List.pairwise_map.mpr ?_,?_⟩
  · apply List.Pairwise.imp _ (List.nodup_finRange k)
    intro i j ne C c
    rcases cases_formula c with ⟨s,rfl⟩ | ⟨⟨s,w⟩,_,rfl⟩ | ⟨w,rfl⟩
    · by_cases d : i = s
      · subst s; exact .inr (gap_select _ (Ne.symm ne))
      exact .inl (gap_select _ d)
    · exact .inl (gap_trigger _ _ _)
    exact .inl (gap_block hk _ _)
  · apply List.Pairwise.imp_of_mem _ (keys_nd _ _)
    intro p t a b ne C c
    rcases cases_formula c with ⟨s,rfl⟩ | ⟨w,m,rfl⟩ | ⟨w,rfl⟩
    · exact .inl (fault_select _ _)
    · by_cases d : p = w
      · subst w; exact .inr (fault_trigger b m (Ne.symm ne))
      exact .inl (fault_trigger a m d)
    exact .inl (fault_block _ _)
  · intro u m v n C c
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp n
    rcases cases_formula c with ⟨s,rfl⟩ | ⟨⟨s,w⟩,_,rfl⟩ | ⟨w,rfl⟩
    · exact .inr (fault_select _ _)
    · exact .inl (gap_trigger _ _ _)
    exact .inr (fault_block _ _)
  · apply List.Pairwise.imp _ (words_nd k q)
    intro a b ne C c
    rcases cases_formula c with ⟨s,rfl⟩ | ⟨⟨s,w⟩,_,rfl⟩ | ⟨w,rfl⟩
    · exact .inl (point_select _ _)
    · exact .inl (point_trigger _ _ _)
    by_cases d : a = w
    · subst w; exact .inr (point_block hk (Ne.symm ne))
    exact .inl (point_block hk d)
  intro u m v n C c
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp n
  rcases cases_formula c with ⟨s,rfl⟩ | ⟨⟨s,w⟩,_,rfl⟩ | ⟨a,rfl⟩
  · exact .inr (point_select _ _)
  · exact .inr (point_trigger _ _ _)
  rcases List.mem_append.mp m with t | t
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp t
    exact .inl (gap_block hk _ _)
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp t
  exact .inl (fault_block _ _)

end
end Beavers.Projection
