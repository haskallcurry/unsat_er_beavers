import Beavers.Residual

/-! If all clauses have width at least three, average the total number
of remaining clauses over all possible first split variables. Otherwise
branch on the literals of a shortest clause, closing one path early. -/
namespace Beavers.Small
open Classical

noncomputable def vars (C : Clause) (L : List Nat) :=
  L.filter fun i => decide (C (i,true) ∨ C (i,false))

theorem mem_vars {C L i} : i ∈ vars C L ↔ i ∈ L ∧ (C (i,true) ∨ C (i,false)) := by
  simp [vars]

noncomputable def branches (F : CNF) (i : Nat) : Nat :=
  (dropLit F (i,true)).length + (dropLit F (i,false)).length

private theorem incidence (C : Clause) (F : CNF) (L : List Nat) :
    (L.map (branches (C :: F))).sum + (vars C L).length ≤
    (L.map (branches F)).sum + 2*L.length := by
  induction L with
  | nil => simp [vars]
  | cons i L ih =>
    have step : branches (C :: F) i + (if C (i,true) ∨ C (i,false) then 1 else 0) ≤
        branches F i + 2 := by
      by_cases a : C (i,true) <;> by_cases b : C (i,false) <;>
        simp [branches,dropLit,a,b] <;> omega
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have eq : (vars C (i :: L)).length =
        (vars C L).length + (if C (i,true) ∨ C (i,false) then 1 else 0) := by
      by_cases a : C (i,true) ∨ C (i,false) <;> simp [vars,a]
    omega

private theorem sum_branches {F : CNF} {L}
    (wide : ∀ C ∈ F, 3 ≤ (vars C L).length) :
    (L.map (branches F)).sum + 3*F.length ≤ 2*L.length*F.length := by
  induction F with
  | nil =>
    clear wide
    induction L with
    | nil => simp
    | cons i L ih => simp [branches,dropLit] at ih ⊢; exact ih
  | cons C F ih =>
    have := ih (fun D d => wide D (List.mem_cons_of_mem _ d))
    have := wide C List.mem_cons_self
    have := incidence C F L
    rw [List.length_cons,Nat.mul_succ (2*L.length)]
    omega

private theorem min_avg (f : Nat → Nat) (L : List Nat) (h : 0 < L.length) :
    ∃ i ∈ L, f i * L.length ≤ (L.map f).sum := by
  have min_ex : ∃ i ∈ L, ∀ j ∈ L, f i ≤ f j := by
    induction L with
    | nil => contradiction
    | cons i L ih =>
      by_cases z : 0 < L.length
      · obtain ⟨j,m,t⟩ := ih z
        by_cases le : f i ≤ f j
        · exact ⟨i,List.mem_cons_self,by
            intro a b; rcases List.mem_cons.mp b with rfl | p
            · exact Nat.le_refl _
            · exact Nat.le_trans le (t a p)⟩
        · exact ⟨j,List.mem_cons_of_mem _ m,by
            intro a b; rcases List.mem_cons.mp b with rfl | p
            · omega
            · exact t a p⟩
      · have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact ⟨i,by simp [this]⟩
  obtain ⟨i,m,t⟩ := min_ex
  refine ⟨i,m,?_⟩
  clear h m
  induction L with
  | nil => simp
  | cons j L ih =>
    have := ih (fun a b => t a (List.mem_cons_of_mem _ b))
    have := t j List.mem_cons_self
    rw [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons]
    omega

theorem pivot {F : CNF} {L : List Nat} (h : 0 < L.length)
    (wide : ∀ C ∈ F, 3 ≤ (vars C L).length) :
    ∃ i ∈ L, branches F i * L.length + 3*F.length ≤ 2*L.length*F.length := by
  obtain ⟨i,m,t⟩ := min_avg (branches F) L h
  exact ⟨i,m,Nat.le_trans (Nat.add_le_add_right t _) (sum_branches wide)⟩

theorem Problem.clean {F A L} (s : Problem F A L) :
    ∃ G : CNF, G ⊆ F ∧ G.length ≤ F.length ∧ Problem G A L ∧
      ∀ C ∈ G, ∃ v, ¬ Sat v C := by
  let G := F.filter fun C => decide (∃ v, ¬ Sat v C)
  have sub : G ⊆ F := List.filter_sublist.subset
  refine ⟨G,sub,List.length_filter_le ..,⟨⟨s.valid,?_⟩,s.nd,s.free,
    fun C c => s.scope C (sub c)⟩,fun _ m => of_decide_eq_true (List.mem_filter.mp m).2⟩
  intro v t h
  apply s.cover v t
  intro C c
  exact byContradiction fun p => p (h C (List.mem_filter.mpr ⟨c,decide_eq_true ⟨v,p⟩⟩))

theorem short_leaf {F A L C H k} (s : Problem F A L) (sub : F ⊆ H) (c : C ∈ F)
    (z : vars C L = []) : Prove H A k := by
  apply Prove.leaf (sub c)
  rintro ⟨i,b⟩ p
  apply (s.scope C c (i,b) p).resolve_right
  intro m
  have : i ∈ vars C L := mem_vars.mpr ⟨m,by cases b <;> simp [p]⟩
  rw [z] at this
  contradiction

theorem shrink_vars {C L i} (m : i ∈ vars C L) (nd : L.Nodup) :
    (vars C (L.erase i)).length < (vars C L).length := by
  apply Nat.lt_of_not_ge
  intro ge
  have eq : vars C (L.erase i) = vars C L := (List.erase_sublist.filter _).eq_of_length_le ge
  rw [← eq] at m
  exact nd.not_mem_erase (mem_vars.mp m).1

def Solves (n m k : Nat) := ∀ {F A L H}, Problem F A L → F ⊆ H → L.length = n →
    F.length ≤ m → Prove H A k

theorem unit_bound {F A L C H k m} (s : Problem F A L) (sub : F ⊆ H) (c : C ∈ F)
    (v : Assignment) (bad : ¬ Sat v C) (short : (vars C L).length ≤ 1) (len : F.length ≤ m)
    (ih : Solves (L.length-1) (m-1) k) : Prove H A (k+1) := by
  by_cases z : vars C L = []
  · exact short_leaf s sub c z
  obtain ⟨i,t⟩ := List.exists_mem_of_ne_nil _ z
  have lt := shrink_vars t s.nd
  obtain ⟨a,p⟩ := mem_vars.mp t
  have cp : C (i,!v i) := by
    have ne : ¬ C (i,v i) := fun r => bad ⟨_,r,rfl⟩
    cases e : v i <;> simp [e] at ne ⊢ <;> grind
  have d := drop_one c cp
  have q := ih (s.step a (!v i)) (List.Subset.trans drop_sub sub)
    (List.length_erase_of_mem a) (by omega)
  have x : C ∈ dropLit F (i,v i) :=
    in_drop.mpr ⟨c,fun r => bad ⟨_,r,rfl⟩⟩
  have p := short_leaf (k := 0) (s.step a (v i)) (List.Subset.trans drop_sub sub) x
    (List.eq_nil_of_length_eq_zero (by omega))
  cases e : v i <;> rw [e] at p q
  · exact (p.split q).mono (by omega)
  · exact q.split p

theorem Problem.pure {F A L i b} (s : Problem F A L) (a : i ∈ L)
    (no : ∀ D ∈ F, ¬ D (i,!b)) : Problem (dropLit F (i,b)) A (L.erase i) where
  toState := forget (s.toState.branch (l := (i,b)) ⟨s.free i a _,s.free i a _⟩)
    ⟨s.free i a _,s.free i a _⟩ (fun D d => no D (drop_sub d))
  nd := s.nd.erase i
  free := fun j m => s.free j (List.mem_of_mem_erase m)
  scope := by
    rintro D d ⟨j,t⟩ p
    obtain ⟨c,n⟩ := in_drop.mp d
    rcases s.scope D c _ p with h | h
    · exact Or.inl h
    · have ne : j ≠ i := by
        rintro rfl
        have := no D c
        cases b <;> cases t <;> simp_all
      exact Or.inr ((List.mem_erase_of_ne ne).mpr h)

theorem binary_bound {F A L C H k j m} (s : Problem F A L) (sub : F ⊆ H) (c : C ∈ F)
    (v : Assignment) (bad : ¬ Sat v C) (short : (vars C L).length ≤ 2) (len : F.length ≤ m)
    (ih : Solves (L.length-1) (m-1) k) (ih' : Solves (L.length-2) (m-2) j) :
    Prove H A (k+j+2) := by
  by_cases z : vars C L = []
  · exact short_leaf s sub c z
  obtain ⟨i,t⟩ := List.exists_mem_of_ne_nil _ z
  have lt := shrink_vars t s.nd
  obtain ⟨a,p⟩ := mem_vars.mp t
  have cp : C (i,!v i) := by
    have ne : ¬ C (i,v i) := fun r => bad ⟨_,r,rfl⟩
    cases e : v i <;> simp [e] at ne ⊢ <;> grind
  have d := drop_one c cp
  have el := List.length_erase_of_mem a
  by_cases ex : ∃ D ∈ F, D (i,v i)
  · obtain ⟨D,e,p'⟩ := ex
    have l := drop_one e p'
    have q := ih (s.step a (!v i)) (List.Subset.trans drop_sub sub) el (by omega)
    have x : C ∈ dropLit F (i,v i) :=
      in_drop.mpr ⟨c,fun r => bad ⟨_,r,rfl⟩⟩
    have p := unit_bound (m := m-1) (k := j) (s.step a (v i))
      (List.Subset.trans drop_sub sub) x v bad (by omega) (by omega)
      (by rw [el]; exact ih')
    cases w : v i <;> rw [w] at p q
    · exact (p.split q).mono (by omega)
    · exact (q.split p).mono (by omega)
  · have a' := s.pure (b := !v i) a (by
      intro D e h; rw [Bool.not_not] at h; exact ex ⟨D,e,h⟩)
    exact (ih a' (List.Subset.trans drop_sub sub) el (by omega)).mono (by omega)

end Beavers.Small
