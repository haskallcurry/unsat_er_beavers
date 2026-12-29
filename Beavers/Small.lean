import Beavers.Upper

/-! Resolution for small clause budgets, by branching under partial assignments.
A lists the literals already made false. -/
namespace Beavers.Small
open Classical

def flip (l : Lit) : Lit := (l.1,!l.2)
@[simp] theorem flip_flip (l) : flip (flip l) = l := by simp [flip]

def Below (C A : Clause) := ∀ l, C l → A l
def Short (A C : Clause) := ∃ l, Below C (add l A)
def Free (A : Clause) (l : Lit) := ¬ A l ∧ ¬ A (flip l)
noncomputable def dropLit (F : CNF) (l : Lit) := F.filter fun C => decide (¬ C l)

@[simp] theorem in_drop {C F l} : C ∈ dropLit F l ↔ C ∈ F ∧ ¬ C l := by
  simp [dropLit]

theorem drop_one {F l C} (c : C ∈ F) (p : C l) :
    (dropLit F l).length + 1 ≤ F.length := by
  apply Nat.lt_of_not_ge
  intro ge
  have eq : dropLit F l = F := List.filter_sublist.eq_of_length_le ge
  have : C ∈ dropLit F l := by rw [eq]; exact c
  exact (in_drop.mp this).2 p

theorem drop_two {F l C D} (c : C ∈ F) (d : D ∈ F) (ne : C ≠ D) (p : C l) (q : D l) :
    (dropLit F l).length + 2 ≤ F.length := by
  induction F with
  | nil => simp at c
  | cons E F ih =>
    by_cases h : E l
    · have lt : (dropLit F l).length + 1 ≤ F.length := by
        rcases List.mem_cons.mp c with rfl | a
        · exact drop_one ((List.mem_cons.mp d).resolve_left (Ne.symm ne)) q
        · exact drop_one a p
      simp [dropLit,h] at lt ⊢
      omega
    · have lt := ih ((List.mem_cons.mp c).resolve_left (by rintro rfl; contradiction))
          ((List.mem_cons.mp d).resolve_left (by rintro rfl; contradiction))
      simp [dropLit,h] at lt ⊢
      omega

structure State (F : CNF) (A : Clause) : Prop where
  valid : ∃ v, ¬ Sat v A
  cover : ∀ v, ¬ Sat v A → ¬ Models v F

theorem State.bad {F A} (s : State F A) :
    ∃ C ∈ F, ∃ v, ¬ Sat v A ∧ ¬ Sat v C := by
  obtain ⟨v,h⟩ := s.valid
  exact byContradiction fun no => s.cover v h (fun C c =>
    byContradiction fun f => no ⟨C,c,v,h,f⟩)

theorem State.pos {F A} (s : State F A) : 0 < F.length := by
  obtain ⟨_,c,_⟩ := s.bad
  exact List.length_pos_of_mem c

theorem State.branch {F A l} (s : State F A) (f : Free A l) :
    State (dropLit F l) (add (flip l) A) := by
  obtain ⟨i,b⟩ := l
  constructor
  · obtain ⟨v,h⟩ := s.valid
    refine ⟨setVar v i b,?_⟩
    rintro ⟨⟨j,a⟩,p,q⟩
    rcases p with eq | p
    · simp [flip] at eq
      obtain ⟨rfl,rfl⟩ := eq
      simp [setVar] at q
    · by_cases eq : j = i
      · subst j
        simp [setVar] at q
        subst a
        exact f.1 p
      · exact h ⟨(j,a),p,by simpa [setVar,eq] using q⟩
  · intro v h m
    apply s.cover v (fun ⟨l,p,q⟩ => h ⟨l,Or.inr p,q⟩)
    intro C c
    by_cases p : C (i,b)
    · have ne : v i ≠ !b := fun eq => h ⟨flip (i,b),Or.inl rfl,eq⟩
      exact ⟨(i,b),p,by simp; cases b <;> simp_all⟩
    · exact m C (in_drop.mpr ⟨c,p⟩)

def PairIn (F : CNF) (P : Clause → Prop) :=
  ∃ C ∈ F, ∃ D ∈ F, C ≠ D ∧ P C ∧ P D

def Live (A C : Clause) := ∃ v, ¬ Sat v A ∧ ¬ Sat v C

theorem free_of_live {A C l} (h : Live A C) (p : C l) (a : ¬ A l) : Free A l := by
  obtain ⟨v,u,w⟩ := h
  refine ⟨a,fun q => u ⟨flip l,q,?_⟩⟩
  have ne : v l.1 ≠ l.2 := fun e => w ⟨l,p,e⟩
  simp only [flip]
  cases e : l.2 <;> simp_all

theorem new_short {A C l} (h : Short (add l A) C) (old : ¬ Short A C) : C l := by
  obtain ⟨a,p⟩ := h
  exact byContradiction fun ne => old ⟨a,fun b q =>
    (p b q).imp_right (fun t => t.resolve_left (by rintro rfl; contradiction))⟩

/-- With no closed leaf, either two clauses are units, or some free
literal occurs twice. Otherwise one can keep satisfying the sole unit
(or any live clause), creating at most one new unit each time. -/
theorem dichotomy {F A} (s : State F A) (no : ∀ C ∈ F, ¬ Below C A) :
    PairIn F (fun C => Live A C ∧ Short A C) ∨
    ∃ l, Free A l ∧ PairIn F (fun C => C l) := by
  induction F using (measure (fun L : CNF => L.length)).wf.induction generalizing A with
  | h F ih =>
    by_cases two : PairIn F (fun C => Live A C ∧ Short A C)
    · exact Or.inl two
    right
    have pick : ∃ C ∈ F, Live A C ∧ ∀ D ∈ F, Live A D → Short A D → D = C := by
      by_cases ex : ∃ C ∈ F, Live A C ∧ Short A C
      · obtain ⟨C,c,t⟩ := ex
        exact ⟨C,c,t.1,fun D d v a => byContradiction fun ne => two ⟨D,d,C,c,ne,⟨v,a⟩,t⟩⟩
      · obtain ⟨C,c,t⟩ := s.bad
        exact ⟨C,c,t,fun D d v a => False.elim (ex ⟨D,d,v,a⟩)⟩
    obtain ⟨C,c,t,uniq⟩ := pick
    have ex : ∃ l, C l ∧ ¬ A l := byContradiction fun hn =>
      no C c (fun l p => byContradiction fun q => hn ⟨l,p,q⟩)
    obtain ⟨l,p,a⟩ := ex
    have f := free_of_live t p a
    have old {D} (d : D ∈ dropLit F l) (v : Live (add (flip l) A) D) : ¬ Short A D := by
      obtain ⟨w,u,b⟩ := v
      obtain ⟨dd,ne⟩ := in_drop.mp d
      intro sh
      have eq := uniq D dd ⟨w,fun ⟨j,r,q⟩ => u ⟨j,Or.inr r,q⟩,b⟩ sh
      exact ne (eq.symm ▸ p)
    have ns : ∀ D ∈ dropLit F l, ¬ Below D (add (flip l) A) := by
      intro D d b
      obtain ⟨v,u⟩ := (s.branch f).valid
      exact old d ⟨v,u,fun ⟨j,r,q⟩ => u ⟨j,b j r,q⟩⟩ ⟨_,b⟩
    rcases ih _ (drop_one c p) (s.branch f) ns with ⟨D,d,E,e,ne,⟨v,b⟩,w,g⟩ | ⟨j,h,D,d,E,e,ne,b,g⟩
    · exact ⟨flip l,⟨f.2,by simpa using f.1⟩,D,(in_drop.mp d).1,E,(in_drop.mp e).1,ne,
        new_short b (old d v),new_short g (old e w)⟩
    · exact ⟨j,⟨fun r => h.1 (Or.inr r),fun r => h.2 (Or.inr r)⟩,
        D,(in_drop.mp d).1,E,(in_drop.mp e).1,ne,b,g⟩

theorem free_flip {A l} (h : Free A l) : Free A (flip l) :=
  ⟨h.2,by simpa using h.1⟩

theorem State.other {F A l} (s : State F A) (f : Free A l) :
    State (dropLit F (flip l)) (add l A) := by
  simpa using s.branch (free_flip f)

theorem split {H A l k j t}
    (p : Prove H (add l A) k) (q : Prove H (add (flip l) A) j)
    (le : k+j+1 ≤ t) : Prove H A t := by
  have r : Prove H A (k+j+1) := by
    obtain ⟨i,b⟩ := l
    cases b
    · rw [Nat.add_comm k j]; exact q.split p
    · exact p.split q
  exact r.mono le

theorem pair_short {F A} (s : State F A) (no : ∀ C ∈ F, ¬ Below C A)
    (len : F.length ≤ 2) : PairIn F (fun C => Live A C ∧ Short A C) := by
  rcases dichotomy s no with h | ⟨l,f,C,c,D,d,ne,p,q⟩
  · exact h
  · have := drop_two c d ne p q
    have := (s.branch f).pos
    omega

theorem unit_step {F A C} (s : State F A) (no : ∀ C ∈ F, ¬ Below C A)
    (c : C ∈ F) (live : Live A C) (sh : Short A C) :
    ∃ l, Below C (add l A) ∧ State (dropLit F l) (add (flip l) A) ∧
      (dropLit F l).length < F.length := by
  obtain ⟨l,p⟩ := sh
  have hl : C l := byContradiction fun ne =>
    no C c (fun j q => (p j q).resolve_left (by rintro rfl; contradiction))
  have a : ¬ A l := fun h => no C c (fun j q =>
    (p j q).elim (fun e => e.symm ▸ h) id)
  exact ⟨l,p,s.branch (free_of_live live hl a),drop_one c hl⟩

def Repeated (F : CNF) (l : Lit) := PairIn F (fun C => C l)

theorem Repeated.drop {F l} (h : Repeated F l) : (dropLit F l).length + 2 ≤ F.length := by
  obtain ⟨_,c,_,d,ne,p,q⟩ := h
  exact drop_two c d ne p q

theorem Repeated.mono {F G l} (h : Repeated F l) (s : F ⊆ G) : Repeated G l := by
  obtain ⟨C,c,D,d,ne,p,q⟩ := h
  exact ⟨C,s c,D,s d,ne,p,q⟩

def HasUnit (F : CNF) (A : Clause) := ∃ C ∈ F, Live A C ∧ Short A C

theorem no_closed {F A} (s : State F A) (unit : ¬ HasUnit F A) :
    ∀ C ∈ F, ¬ Below C A := by
  intro C c b
  obtain ⟨v,h⟩ := s.valid
  exact unit ⟨C,c,⟨v,h,fun ⟨l,p,q⟩ => h ⟨l,b l p,q⟩⟩,
    (0,true),fun l p => Or.inr (b l p)⟩

theorem balanced {F A} (s : State F A) (len : F.length ≤ 4) (unit : ¬ HasUnit F A) :
    ∃ l, Free A l ∧ Repeated F l ∧ Repeated F (flip l) := by
  have no := no_closed s unit
  rcases dichotomy s no with ⟨C,c,_,_,_,t,_⟩ | ⟨l,f,C,c,D,d,ne,p,q⟩
  · exact False.elim (unit ⟨C,c,t⟩)
  have lt := drop_two c d ne p q
  have b := s.branch f
  have fresh {E} (e : E ∈ dropLit F l) (v : Live (add (flip l) A) E) : ¬ Short A E := by
    obtain ⟨w,u,g⟩ := v
    exact fun sh => unit ⟨E,(in_drop.mp e).1,⟨w,fun ⟨j,r,h⟩ => u ⟨j,Or.inr r,h⟩,g⟩,sh⟩
  have n : ∀ E ∈ dropLit F l, ¬ Below E (add (flip l) A) := by
    intro E e a
    obtain ⟨v,u⟩ := b.valid
    exact fresh e ⟨v,u,fun ⟨j,r,h⟩ => u ⟨j,a j r,h⟩⟩ ⟨_,a⟩
  obtain ⟨E,e,J,j,neq,⟨v,t⟩,w,g⟩ := pair_short b n (by omega)
  exact ⟨l,f,⟨C,c,D,d,ne,p,q⟩,E,(in_drop.mp e).1,J,(in_drop.mp j).1,neq,
    new_short t (fresh e v),new_short g (fresh j w)⟩

theorem small {F A H} (s : State F A) (sub : F ⊆ H) (len : F.length ≤ 4) :
    Prove H A (F.length-1) := by
  induction F using (measure (fun L : CNF => L.length)).wf.induction generalizing A with
  | h F ih =>
    by_cases closed : ∃ C ∈ F, Below C A
    · obtain ⟨C,c,p⟩ := closed
      exact Prove.leaf (sub c) p
    have no : ∀ C ∈ F, ¬ Below C A := fun C c p => closed ⟨C,c,p⟩
    by_cases unit : HasUnit F A
    · obtain ⟨C,c,v,t⟩ := unit
      obtain ⟨l,p,b,lt⟩ := unit_step s no c v t
      have pos := b.pos
      exact split (k := 0) (Prove.leaf (sub c) p)
        (ih _ lt b (fun _ a => sub (in_drop.mp a).1) (by omega)) (by omega)
    obtain ⟨l,f,p,q⟩ := balanced s len unit
    have lt := p.drop
    have rt := q.drop
    have b := s.branch f
    have r := s.other f
    have x := b.pos
    have y := r.pos
    exact split (ih _ (show (dropLit F (flip l)).length < F.length by omega) r
        (fun _ a => sub (in_drop.mp a).1) (by omega))
      (ih _ (show (dropLit F l).length < F.length by omega) b
        (fun _ a => sub (in_drop.mp a).1) (by omega)) (by omega)

theorem initial {F} (u : Unsat F) : State F empty :=
  ⟨⟨fun _ => false,by simp [Sat,empty]⟩,fun v _ => u v⟩

theorem refute_small {F : CNF} (u : Unsat F) (len : F.length ≤ 4) :
    Refutes F (F.length-1) := (small (initial u) (List.Subset.refl _) len).finish

end Beavers.Small
