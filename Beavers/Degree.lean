import Beavers.Incidence

/-! A five-clause residual problem can require five resolutions only if
every variable still in use occurs at least twice in each polarity. -/
namespace Beavers.Small
open Classical

theorem unit_cap {F A H m} (s : State F A) (sub : F ⊆ H) (unit : HasUnit F A)
    (len : F.length ≤ m+1) : Prove H A (cap m+1) := by
  by_cases closed : ∃ C ∈ F, Below C A
  · obtain ⟨C,c,p⟩ := closed
    exact Prove.leaf (sub c) p
  obtain ⟨C,c,v,t⟩ := unit
  obtain ⟨l,p,b,lt⟩ := unit_step s (fun D d q => closed ⟨D,d,q⟩) c v t
  exact split (k := 0) (Prove.leaf (sub c) p)
    (by_clauses m b (List.Subset.trans drop_sub sub) (by omega)) (by omega)

theorem no_unit_child {F A l} (unit : ¬ HasUnit F A) (s : State (dropLit F l) (add (flip l) A)) :
    ∀ C ∈ dropLit F l, ¬ Below C (add (flip l) A) := by
  intro C c t
  obtain ⟨v,h⟩ := s.valid
  exact unit ⟨C,drop_sub c,⟨v,fun ⟨j,p,q⟩ => h ⟨_,Or.inr p,q⟩,
    fun ⟨j,p,q⟩ => h ⟨_,t j p,q⟩⟩,_,t⟩

theorem four_without_unit {F A} (s : State F A) (unit : ¬ HasUnit F A) : 4 ≤ F.length := by
  rcases dichotomy s (no_closed s unit) with ⟨C,c,_,_,_,t,_⟩ | ⟨l,f,C,c,D,d,ne,p,q⟩
  · exact False.elim (unit ⟨C,c,t⟩)
  have := drop_two c d ne p q
  by_cases big : 2 < (dropLit F l).length
  · omega
  obtain ⟨E,e,X,x,h,_⟩ := pair_short (s.branch f) (no_unit_child unit (s.branch f)) (by omega)
  have nd : [E,X].Nodup := by simp [h]
  have lt := nd.length_le_of_subset (show [E,X] ⊆ dropLit F l by simp [List.cons_subset,e,x])
  simp at lt
  omega

/-- Eliminate a variable with a single negative occurrence (or the
sign-reversed case), charging at most one step per positive occurrence. -/
theorem cheap_elim {F A H l D t m} (s : State F A) (sub : F ⊆ H) (f : Free A l)
    (d : D ∈ F) (q : D (flip l)) (bal : ¬ Repeated F (flip l))
    (cost : F.length ≤ (dropLit F l).length + t) (len : F.length ≤ m+1) :
    Prove H A (cap m+t) := by
  obtain ⟨G,r,p,g,h⟩ := derive_elim sub (sub d) q
  have lt := drop_one d q
  have z : (eliminate l D F).length ≤ m := by simp only [eliminate,List.length_map]; omega
  obtain ⟨J,k,C,u,c,b,w⟩ := by_clauses m (state_elim s f bal d q) g z
  exact ⟨J,r+k,C,p.trans u,c,b,by omega⟩

theorem five_sparse {F A H l} (s : State F A) (sub : F ⊆ H) (len : F.length ≤ 5)
    (f : Free A l) (some : ∃ C ∈ F, C l) (bal : ¬ Repeated F (flip l)) :
    Prove H A 4 := by
  by_cases unit : HasUnit F A
  · exact unit_cap (m := 4) s sub unit len
  obtain ⟨C,c,p⟩ := some
  have b := s.branch f
  have lt := drop_one c p
  by_cases ex : ∃ D ∈ F, D (flip l)
  · obtain ⟨D,d,q⟩ := ex
    by_cases cheap : F.length ≤ (dropLit F l).length+1
    · exact cheap_elim (t := 1) (m := 4) s sub f d q bal cheap len
    have sh : HasUnit (dropLit F l) (add (flip l) A) :=
      byContradiction fun no => by have := four_without_unit b no; omega
    obtain ⟨j,jf,z,lz,_⟩ := follow drop_sub unit f b bal sh
    have inc : dropLit (dropLit F l) j ⊆ F := List.Subset.trans drop_sub drop_sub
    have js := List.Subset.trans inc sub
    by_cases hit : ∃ X ∈ F, X (flip j)
    · obtain ⟨X,x,a⟩ := hit
      have := drop_one x a
      by_cases endNow : ∃ Y ∈ dropLit (dropLit F l) j, Below Y (add (flip j) A)
      · obtain ⟨Y,y,h⟩ := endNow
        exact split (small (s.other jf) (List.Subset.trans drop_sub sub) (by omega))
          (k := _) (j := 0) (Prove.leaf (js y) h) (by omega)
      obtain ⟨E,e,Y,y,ne,⟨v,t⟩,w,g⟩ := pair_short z (fun C c h => endNow ⟨C,c,h⟩) (by omega)
      have old {R} (r : R ∈ dropLit (dropLit F l) j) (u : Live (add (flip j) A) R) :
          ¬ Short A R := by
        obtain ⟨a,h,n⟩ := u
        exact fun t => unit ⟨R,inc r,⟨a,fun ⟨b,i,q⟩ => h ⟨b,Or.inr i,q⟩,n⟩,t⟩
      have := drop_two (inc e) (inc y) ne (new_short t (old e v)) (new_short g (old y w))
      exact split (small (s.other jf) (List.Subset.trans drop_sub sub) (by omega))
        (small z js (by omega)) (by omega)
    · have u := forget z jf (fun X x a => hit ⟨X,inc x,a⟩)
      exact (small u js (by omega)).mono (by omega)
  · have u := forget b f (fun D d q => ex ⟨D,drop_sub d,q⟩)
    exact (small u (List.Subset.trans drop_sub sub) (by omega)).mono (by omega)

def Occurs (F : CNF) (l : Lit) := ∃ C ∈ F, C l
noncomputable def freq (F : CNF) (l : Lit) := (F.filter fun C => decide (C l)).length

theorem freq_add (F l) : freq F l + (dropLit F l).length = F.length := by
  induction F with
  | nil => simp [freq,dropLit]
  | cons C F ih => by_cases p : C l <;> simp [freq,dropLit,p] at ih ⊢ <;> omega

theorem Repeated.two {F l} (t : Repeated F l) : 2 ≤ freq F l := by
  have := t.drop
  have := freq_add F l
  omega

theorem occurs_iff {F l} : Occurs F l ↔ 0 < freq F l := by
  constructor
  · rintro ⟨C,c,p⟩
    have := drop_one c p
    have := freq_add F l
    omega
  · intro p
    obtain ⟨C,c⟩ := List.exists_mem_of_length_pos p
    obtain ⟨a,t⟩ := List.mem_filter.mp c
    exact ⟨C,a,of_decide_eq_true t⟩

theorem freq_drop {F l j} : freq (dropLit F l) j ≤ freq F j :=
  (List.filter_sublist.filter _).length_le

theorem freq_decrease {F l j C} (c : C ∈ F) (p : C l) (q : C j) :
    freq (dropLit F l) j < freq F j := by
  apply Nat.lt_of_not_ge
  intro ge
  have eq := List.Sublist.eq_of_length_le (List.filter_sublist.filter _) ge
  have m : C ∈ (dropLit F l).filter (fun X => decide (X j)) := by
    erw [eq]; exact List.mem_filter.mpr ⟨c,decide_eq_true q⟩
  exact (in_drop.mp (List.mem_filter.mp m).1).2 p

theorem freq_survives {F l j C} (c : C ∈ F) (p : C l) (q : ¬ C j) (le : freq F l ≤ freq F j) :
    Occurs (dropLit F l) j := by
  apply byContradiction
  intro no
  have eq : dropLit (dropLit F l) j = dropLit F l := by
    apply List.filter_eq_self.mpr
    intro D d
    exact decide_eq_true fun t => no ⟨D,d,t⟩
  have strict : (dropLit (dropLit F l) j).length < (dropLit F j).length := by
    apply Nat.lt_of_not_ge
    intro ge
    have h := List.Sublist.eq_of_length_le (List.filter_sublist.filter _) ge
    have m : C ∈ dropLit (dropLit F l) j := by
      change dropLit (dropLit F l) j = dropLit F j at h
      rw [h]; exact in_drop.mpr ⟨c,q⟩
    exact (in_drop.mp (in_drop.mp m).1).2 p
  have := freq_add F l
  have := freq_add F j
  rw [eq] at strict; omega

theorem Live.opposite {C A l} (v : Live A C) (p : C l) : ¬ C (flip l) := by
  obtain ⟨v,_,u⟩ := v
  intro t
  have ne : v l.1 ≠ l.2 := fun e => u ⟨l,p,e⟩
  exact u ⟨_,t,by simp [flip]; cases e : l.2 <;> simp_all⟩

theorem State.prune {F A} (s : State F A) :
    ∃ G : CNF, G ⊆ F ∧ G.length ≤ F.length ∧ State G A ∧ ∀ C ∈ G, Live A C := by
  let G := F.filter fun C => decide (Live A C)
  refine ⟨G,List.filter_sublist.subset,List.length_filter_le ..,⟨s.valid,?_⟩,
    fun _ m => of_decide_eq_true (List.mem_filter.mp m).2⟩
  intro v t h
  apply s.cover v t
  intro C c
  exact byContradiction fun p => p (h C (List.mem_filter.mpr ⟨c,decide_eq_true ⟨v,t,p⟩⟩))

def Regular (F : CNF) (A : Clause) :=
  ∀ l, Free A l → Occurs F l → freq F l = 2 ∧ freq F (flip l) = 2

/-- In a regular input a split deletes two clauses on each side.
Each deleted clause has another literal, whose opposite still occurs
while that literal itself is left with at most one occurrence. -/
theorem Regular.child {F A l} (reg : Regular F A) (unit : ¬ HasUnit F A)
    (live : ∀ C ∈ F, Live A C) (f : Free A l) (hit : Occurs F l) :
    ∃ k, Free (add (flip l) A) k ∧ Occurs (dropLit F l) k ∧
      ¬ Repeated (dropLit F l) (flip k) ∧ freq (dropLit F l) k ≤ 2 := by
  have dl := (reg l f hit).1
  obtain ⟨C,c,p⟩ := hit
  have v := live C c
  obtain ⟨j,q,n⟩ : ∃ j, C j ∧ ¬ add l A j := by
    exact byContradiction fun no => unit ⟨C,c,v,l,fun j q => byContradiction fun n => no ⟨j,q,n⟩⟩
  have jf := free_of_live v q (fun a => n (Or.inr a))
  have g : Free (add (flip l) A) j := by
    constructor
    · rintro (rfl | a)
      · exact v.opposite p q
      · exact jf.1 a
    · rintro (e | a)
      · exact n (Or.inl (by simpa using congrArg flip e))
      · exact jf.2 a
  obtain ⟨x,y⟩ := reg j jf ⟨C,c,q⟩
  refine ⟨flip j,free_flip g,freq_survives c p (v.opposite q) (by omega),?_,
    Nat.le_trans freq_drop (by omega)⟩
  rw [flip_flip]
  have := freq_decrease c p q
  exact fun h => by have := h.two; omega

end Beavers.Small
