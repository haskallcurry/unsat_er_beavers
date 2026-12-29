import Beavers.Small

namespace Beavers.Small
open Classical

theorem forget {A F l} (s : State F (add (flip l) A)) (f : Free A l)
    (absent : ∀ C ∈ F, ¬ C (flip l)) : State F A := by
  obtain ⟨i,b⟩ := l
  obtain ⟨v,h⟩ := s.valid
  refine ⟨⟨v,fun ⟨j,p,q⟩ => h ⟨j,Or.inr p,q⟩⟩,?_⟩
  intro w t m
  apply s.cover (setVar w i b)
  · rintro ⟨⟨j,a⟩,p,q⟩
    rcases p with eq | p
    · simp [flip] at eq
      obtain ⟨rfl,rfl⟩ := eq
      simp [setVar] at q
    · by_cases eq : j = i
      · subst j; simp [setVar] at q; subst a; exact f.1 p
      · exact t ⟨(j,a),p,by simpa [setVar,eq] using q⟩
  · intro C c
    obtain ⟨⟨j,a⟩,p,q⟩ := m C c
    refine ⟨(j,a),p,?_⟩
    by_cases eq : j = i
    · subst j
      have ne : a ≠ !b := by rintro rfl; exact absent C c p
      cases b <;> cases a <;> simp_all [setVar]
    · simpa [setVar,eq] using q

theorem drop_sub {F : CNF} {l} : dropLit F l ⊆ F := fun _ h => (in_drop.mp h).1

/-- When just one clause contains the opposite literal and becomes a
unit, follow it. After dropping that clause, the old pivot can be forgotten. -/
theorem follow {F G A l} (sub : G ⊆ F) (unit : ¬ HasUnit F A) (f : Free A l)
    (b : State G (add (flip l) A)) (bal : ¬ Repeated F (flip l))
    (sh : HasUnit G (add (flip l) A)) :
    ∃ k, Free A k ∧ State (dropLit G k) (add (flip k) A) ∧ (dropLit G k).length < G.length ∧
      HasUnit (dropLit F (flip k)) (add k A) ∧ (∃ D ∈ F, D (flip l) ∧ D k ∧ k ≠ flip l) := by
  obtain ⟨E,e,⟨v,u,g⟩,t⟩ := sh
  have ec := sub e
  have old : ¬ Short A E := fun sh =>
    unit ⟨E,ec,⟨v,fun ⟨j,r,h⟩ => u ⟨j,Or.inr r,h⟩,g⟩,sh⟩
  have ep := new_short t old
  obtain ⟨k,a⟩ := t
  have kp : E k := byContradiction fun hn =>
    old ⟨flip l,fun j r => (a j r).resolve_left (by rintro rfl; contradiction)⟩
  have ka : ¬ add (flip l) A k := fun h =>
    old ⟨flip l,fun j r => (a j r).elim (fun eq => eq.symm ▸ h) id⟩
  have kf := free_of_live (A := add (flip l) A) ⟨v,u,g⟩ kp ka
  have kk : Free A k := ⟨fun h => kf.1 (Or.inr h),fun h => kf.2 (Or.inr h)⟩
  have fk : Free (add (flip k) A) l := by
    constructor
    · rintro (eq | h)
      · exact kf.1 (Or.inl (by rw [eq,flip_flip]))
      · exact f.1 h
    · rintro (eq | h)
      · exact kf.2 (Or.inl eq.symm)
      · exact f.2 h
  have r := b.branch kf
  have swap : add (flip k) (add (flip l) A) = add (flip l) (add (flip k) A) := by
    funext j; simp [add,or_left_comm]
  rw [swap] at r
  have z := forget r fk (by
    intro J j h
    obtain ⟨m,n⟩ := in_drop.mp j
    exact bal ⟨J,sub m,E,ec,by rintro rfl; contradiction,h,ep⟩)
  have no : ¬ E (flip k) := by
    intro h
    have ne : v k.1 ≠ k.2 := fun t => g ⟨k,kp,t⟩
    exact g ⟨flip k,h,by simp [flip]; cases u : k.2 <;> simp_all⟩
  refine ⟨k,kk,z,drop_one e kp,⟨E,in_drop.mpr ⟨ec,no⟩,⟨v,?_,g⟩,flip l,?_⟩,E,ec,ep,kp,fun eq => ka (Or.inl eq)⟩
  · rintro ⟨j,rfl | p,q⟩
    · exact g ⟨_,kp,q⟩
    · exact u ⟨j,Or.inr p,q⟩
  · intro j p
    have := a j p
    simp only [add,or_left_comm] at this ⊢
    exact this

/-- Resolve all occurrences of l against the sole clause containing
its opposite. Unaffected clauses are carried along at zero cost. -/
noncomputable def reduce (l : Lit) (D C : Clause) : Clause :=
  if C l then (if l.2 then resolve C D l.1 else resolve D C l.1) else C

noncomputable def eliminate (l : Lit) (D : Clause) (F : CNF) : CNF :=
  (dropLit F (flip l)).map (reduce l D)

theorem reduce_line {H G : CNF} {r l C D} (d : Derive H G r 0) (c : C ∈ G)
    (b : D ∈ G) (p : C l) (q : D (flip l)) :
    Derive H (reduce l D C :: G) (r+1) 0 := by
  obtain ⟨i,a⟩ := l
  cases a <;> simp [reduce,p]
  · exact d.res b c q p
  · exact d.res c b p q

theorem derive_elim {H F : CNF} {l D} (sub : F ⊆ H) (b : D ∈ H) (q : D (flip l)) :
    ∃ G r, Derive H G r 0 ∧ eliminate l D F ⊆ G ∧
      r + (dropLit F l).length ≤ F.length := by
  induction F with
  | nil => exact ⟨_,_,.start,by simp [eliminate,dropLit],by simp [dropLit]⟩
  | cons C F ih =>
    obtain ⟨c,s⟩ := List.cons_subset.mp sub
    obtain ⟨G,r,d,t,h⟩ := ih s
    by_cases p : C l
    · refine ⟨_,_,reduce_line d (d.subset c) (d.subset b) p q,?_,?_⟩
      · intro E e
        obtain ⟨J,j,rfl⟩ := List.mem_map.mp e
        obtain ⟨m,n⟩ := in_drop.mp j
        rcases List.mem_cons.mp m with rfl | m
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (t (List.mem_map.mpr ⟨J,in_drop.mpr ⟨m,n⟩,rfl⟩))
      · simp [dropLit,p] at h ⊢; omega
    · refine ⟨G,r,d,?_,?_⟩
      · intro E e
        obtain ⟨J,j,rfl⟩ := List.mem_map.mp e
        obtain ⟨m,n⟩ := in_drop.mp j
        rcases List.mem_cons.mp m with rfl | m
        · simpa [reduce,p] using d.subset c
        · exact t (List.mem_map.mpr ⟨J,in_drop.mpr ⟨m,n⟩,rfl⟩)
      · simp [dropLit,p] at h ⊢; omega

private theorem sat_reduce {v C D l} (h : Sat v (reduce l D C))
    (p : C l) (q : ¬ Sat (setVar v l.1 l.2) D) :
    Sat (setVar v l.1 (!l.2)) C := by
  obtain ⟨i,b⟩ := l
  obtain ⟨⟨j,a⟩,m,e⟩ := h
  have side : (C (j,a) ∧ (j,a) ≠ (i,b)) ∨ (D (j,a) ∧ (j,a) ≠ (i,!b)) := by
    cases b
    · simpa [reduce,p,resolve,or_comm] using m
    · simpa [reduce,p,resolve] using m
  rcases side with ⟨r,n⟩ | ⟨r,n⟩
  · refine ⟨(j,a),r,?_⟩
    by_cases eq : j = i
    · subst j; cases a <;> cases b <;> simp_all [setVar]
    · simpa [setVar,eq] using e
  · apply False.elim
    apply q
    refine ⟨(j,a),r,?_⟩
    by_cases eq : j = i
    · subst j; cases a <;> cases b <;> simp_all [setVar]
    · simpa [setVar,eq] using e

theorem state_elim {F A l D} (s : State F A) (f : Free A l)
    (bal : ¬ Repeated F (flip l)) (d : D ∈ F) (q : D (flip l)) :
    State (eliminate l D F) A := by
  refine ⟨s.valid,?_⟩
  intro v bad m
  have keep (b) : ¬ Sat (setVar v l.1 b) A := by
    rintro ⟨⟨i,a⟩,p,e⟩
    by_cases eq : i = l.1
    · subst i
      by_cases ne : a = l.2
      · subst a; exact f.1 p
      · have : a = !l.2 := by cases a <;> simp_all
        rw [this] at p
        exact f.2 p
    · exact bad ⟨(i,a),p,by simpa [setVar,eq] using e⟩
  have other {C} (c : C ∈ F) (ne : C ≠ D) : ¬ C (flip l) :=
    fun p => bal ⟨C,c,D,d,ne,p,q⟩
  have unchanged {C} (c : C ∈ F) (ne : C ≠ D) (p : ¬ C l) (b) :
      Sat (setVar v l.1 b) C := by
    have a := m _ (List.mem_map.mpr ⟨C,in_drop.mpr ⟨c,other c ne⟩,rfl⟩)
    apply sat_set (by simpa [reduce,p] using a)
    intro x h
    by_cases e : x = l.2
    · subst x; exact p h
    · have : x = !l.2 := by cases x <;> simp_all
      rw [this] at h
      exact other c ne h
  by_cases sat : Sat (setVar v l.1 l.2) D
  · apply s.cover _ (keep l.2)
    intro C c
    by_cases ne : C = D
    · exact ne.symm ▸ sat
    by_cases p : C l
    · exact ⟨l,p,by simp [setVar]⟩
    · exact unchanged c ne p _
  · apply s.cover _ (keep (!l.2))
    intro C c
    by_cases ne : C = D
    · subst C; exact ⟨flip l,q,by simp [flip,setVar]⟩
    by_cases p : C l
    · exact sat_reduce (m _ (List.mem_map.mpr ⟨C,in_drop.mpr ⟨c,other c ne⟩,rfl⟩)) p sat
    · exact unchanged c ne p _

/-- Clause-only upper bound. After four clauses, two more clauses
double the leaf budget (one more than the step budget). -/
def cap : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | n+5 => 2 * cap (n+3) + 1

theorem cap_step (n) : cap (n+5) = 2 * cap (n+3) + 1 := by rw [cap]

theorem gap (n : Nat) : cap (n+4) + max 2 (n+1) ≤ cap (n+5) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | j+2 =>
      have := ih j (by omega)
      rw [cap_step (j+1),cap_step (j+2)]
      change 2 * cap (j+4) + 1 + max 2 (j+2+1) ≤ 2 * cap (j+5) + 1
      omega

theorem by_clauses (m : Nat) {F A H} (s : State F A) (sub : F ⊆ H) (len : F.length ≤ m) :
    Prove H A (cap m) := by
  induction m using Nat.strongRecOn generalizing F A H with
  | ind m ih =>
    by_cases sm : m ≤ 4
    · have eq : cap m = m-1 := by
        match m with
        | 0 | 1 | 2 | 3 | 4 => rfl
        | _+5 => omega
      exact (small s sub (by omega)).mono (by omega)
    obtain ⟨n,rfl⟩ : ∃ n, m = n+5 := ⟨m-5,by omega⟩
    have budget := gap n
    have pair : ∀ {l}, Free A l → Repeated F l → Repeated F (flip l) →
        Prove H A (cap (n+5)) := by
      intro l f p q
      have := p.drop
      have := q.drop
      exact split (ih (n+3) (by omega) (s.other f) (List.Subset.trans drop_sub sub) (by omega))
        (ih (n+3) (by omega) (s.branch f) (List.Subset.trans drop_sub sub) (by omega))
        (by rw [cap_step n]; omega)
    by_cases closed : ∃ C ∈ F, Below C A
    · obtain ⟨C,c,p⟩ := closed
      exact Prove.leaf (sub c) p
    have no : ∀ C ∈ F, ¬ Below C A := fun C c p => closed ⟨C,c,p⟩
    by_cases unit : HasUnit F A
    · obtain ⟨C,c,v,t⟩ := unit
      obtain ⟨l,p,b,lt⟩ := unit_step s no c v t
      exact split (k := 0) (Prove.leaf (sub c) p)
        (ih (n+4) (by omega) b (List.Subset.trans drop_sub sub) (by omega)) (by omega)
    rcases dichotomy s no with ⟨C,c,_,_,_,t,_⟩ | ⟨l,f,C,c,D,d,ne,p,q⟩
    · exact False.elim (unit ⟨C,c,t⟩)
    have lt := drop_two c d ne p q
    by_cases bal : Repeated F (flip l)
    · exact pair f ⟨C,c,D,d,ne,p,q⟩ bal
    have b := s.branch f
    by_cases ex : ∃ E ∈ F, E (flip l)
    · obtain ⟨E,e,t⟩ := ex
      have rt := drop_one e t
      by_cases cheap : F.length ≤ (dropLit F l).length + max 2 (n+1)
      · obtain ⟨G,r,der,gs,cost⟩ := derive_elim sub (sub e) t
        have el : (eliminate l E F).length ≤ n+4 := by
          simp only [eliminate,List.length_map]; omega
        obtain ⟨J,k,X,h,x,u,w⟩ := ih (n+4) (by omega) (state_elim s f bal e t) gs el
        exact ⟨J,r+k,X,der.trans h,x,u,by omega⟩
      -- A costly elimination leaves at most three clauses on this branch.
      by_cases sh : HasUnit (dropLit F l) (add (flip l) A)
      · obtain ⟨j,jf,z,lz,_⟩ := follow drop_sub unit f b bal sh
        have js : dropLit (dropLit F l) j ⊆ H := List.Subset.trans (List.Subset.trans drop_sub drop_sub) sub
        by_cases hit : ∃ X ∈ F, X (flip j)
        · obtain ⟨X,x,a⟩ := hit
          have := drop_one x a
          exact split (ih (n+4) (by omega) (s.other jf) (List.Subset.trans drop_sub sub) (by omega))
            (small z js (by omega)) (by omega)
        · have u := forget z jf (fun X x a => hit ⟨X,drop_sub (drop_sub x),a⟩)
          exact (small u js (by omega)).mono (by omega)
      · obtain ⟨k,kf,x,y⟩ := balanced b (by omega) sh
        exact pair ⟨fun h => kf.1 (Or.inr h),fun h => kf.2 (Or.inr h)⟩
          (x.mono drop_sub) (y.mono drop_sub)
    · have h := forget b f (fun J a p => ex ⟨J,drop_sub a,p⟩)
      exact (ih (n+4) (by omega) h (List.Subset.trans drop_sub sub) (by omega)).mono (by omega)

end Beavers.Small
