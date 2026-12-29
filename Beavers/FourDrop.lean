import Beavers.TwoSingles

/-! If setting a literal true deletes four clauses and makes two
other variables disappear, the four clauses exhaust all four sign
patterns on the two variables. Three resolutions then replace the
four clauses by one clause omitting both variables. -/
namespace Beavers.Small
open Classical

variable {F A L l x y}

structure Lost (F : CNF) (L : List Nat) (l : Lit) (x : Nat) : Prop where
  mem : x ∈ L
  ne : x ≠ l.1
  gone : ¬ Uses (dropLit F l) x

private theorem peel {C D : Clause} {i} (c : Live A C) (d : Live A D)
    (p : C (i,true)) (q : D (i,false)) {r} (u : resolve C D i r) :
    r.1 ≠ i ∧ (C r ∨ D r) := by
  constructor
  · obtain ⟨j,b⟩ := r
    change j ≠ i
    rintro rfl
    cases b
    · exact c.opposite p (u.resolve_right (fun v => v.2 rfl)).1
    exact d.opposite q (u.resolve_left (fun v => v.2 rfl)).1
  exact u.imp And.left And.left

namespace Lost

theorem hit (u : Lost F L l x) {C b} (c : C ∈ F) (p : C (x,b)) : C l :=
  byContradiction fun t => u.gone ⟨C,in_drop.mpr ⟨c,t⟩,b,p⟩

variable (s : Core F A L) (sat : Saturated F A L) (a : l.1 ∈ L) (full : Full F L)
  (four : freq F l = 4) (u : Lost F L l x) (v : Lost F L l y) (ne : x ≠ y)
include s sat a full four u

theorem two (b) : freq F (x,b) = 2 := by
  have t := s.shared_degree (l := (x,b)) sat u.mem a u.ne (fun _ c p => u.hit c p)
  rw [degree_eq F (x,b)] at t
  have := full (x,b) u.mem
  have := full (flip (x,b)) u.mem
  omega

theorem signs {C} (c : C ∈ F) (p : C l) : C (x,true) ∨ C (x,false) :=
  s.contains_unique (l := (x,true)) sat u.mem a u.ne (fun _ r q => u.hit r q)
    (by change degree F x = _; unfold degree
        rw [two s sat a full four u,two s sat a full four u,four]) _ c p

include v ne

theorem pattern (b d : Bool) : ∃ C ∈ F, C (x,b) ∧ C (y,d) := by
  obtain ⟨C,c,p⟩ := s.occurs (l := (x,b)) u.mem
  have f := two s sat a full four u b
  have w := two s sat a full four v (!d)
  obtain ⟨D,r,q,n⟩ := s.second (l := (x,b)) (by omega) C
  by_cases g : C (y,d)
  · exact ⟨C,c,p,g⟩
  have t := signs s sat a full four v c (u.hit c p)
  have z : C (y,!d) := by cases d <;> simp_all
  have m := s.separate sat u.mem v.mem ne c p z f w r n q
  have e := signs s sat a full four v r (u.hit r q)
  exact ⟨D,r,q,by cases d <;> simp_all⟩

omit sat a full four u v ne in
private theorem outside {C : Clause} {b : Bool} (c : C ∈ F) (p : C (x,b))
    {r} (q : C r) (diff : r ≠ (x,b)) : r.1 ≠ x := by
  obtain ⟨j,t⟩ := r
  change j ≠ x
  rintro rfl
  have : t = !b := by cases b <;> cases t <;> simp_all
  subst t
  exact (s.live C c).opposite p q

/-- A true literal of the combined resolvent belongs to one of the
four original clauses. Fixing x and y to falsify its two local signs
satisfies every other clause that was removed. -/
private theorem collapse {R : Clause}
    (src : ∀ r, R r → r.1 ≠ x ∧ r.1 ≠ y ∧ ∃ C ∈ F, C l ∧ C r) :
    Problem (R :: dropLit F l) A ((L.erase x).erase y) := by
  refine ⟨⟨s.valid,?_⟩,(s.nd.erase _).erase _,?_,?_⟩
  · intro w neg model
    obtain ⟨r,t,h⟩ := model _ List.mem_cons_self
    obtain ⟨nx,ny,C,c,p,q⟩ := src r t
    obtain ⟨b,i⟩ : ∃ b, C (x,b) := (signs s sat a full four u c p).elim
      (fun z => ⟨true,z⟩) (fun z => ⟨false,z⟩)
    obtain ⟨d,j⟩ : ∃ d, C (y,d) := (signs s sat a full four v c p).elim
      (fun z => ⟨true,z⟩) (fun z => ⟨false,z⟩)
    let w' := setVar (setVar w x (!b)) y (!d)
    apply s.cover w'
    · rintro ⟨⟨m,e⟩,g,f⟩
      have mx : m ≠ x := by rintro rfl; exact s.free _ u.mem _ g
      have my : m ≠ y := by rintro rfl; exact s.free _ v.mem _ g
      exact neg ⟨(m,e),g,by simpa [w',setVar,mx,my] using f⟩
    intro E e
    by_cases z : E l
    · by_cases eq : C = E
      · subst E; exact ⟨r,q,by simp [w',setVar,nx,ny,h]⟩
      by_cases xb : E (x,b)
      · have no := s.separate sat u.mem v.mem ne c i j (two s sat a full four u b)
          (two s sat a full four v d) e eq xb
        have g := signs s sat a full four v e z
        have yd : E (y,!d) := by cases d <;> simp_all
        exact ⟨_,yd,by simp [w',setVar]⟩
      have g := signs s sat a full four u e z
      have t : E (x,!b) := by cases b <;> simp_all
      exact ⟨_,t,by simp [w',setVar,ne]⟩
    have m := in_drop.mpr (show E ∈ F ∧ ¬ E l from ⟨e,z⟩)
    exact sat_set (sat_set (model E (List.mem_cons_of_mem _ m))
      (fun b t => u.gone ⟨E,m,b,t⟩)) (fun d t => v.gone ⟨E,m,d,t⟩)
  · exact fun _ m => s.free _ (List.mem_of_mem_erase (List.mem_of_mem_erase m))
  · intro C c r p
    have g : r.1 ≠ x ∧ r.1 ≠ y ∧ (A r ∨ r.1 ∈ L) := by
      rcases List.mem_cons.mp c with rfl | m
      · obtain ⟨t,z,D,d,_,q⟩ := src _ p
        exact ⟨t,z,s.scope D d _ q⟩
      exact ⟨fun eq => u.gone ⟨C,m,r.2,by rw [← eq]; exact p⟩,
        fun eq => v.gone ⟨C,m,r.2,by rw [← eq]; exact p⟩,s.scope C (drop_sub m) _ p⟩
    exact g.2.2.imp_right fun h => (List.mem_erase_of_ne g.2.1).mpr ((List.mem_erase_of_ne g.1).mpr h)

theorem solve {r} (ih : Solves (L.length-2) (F.length-3) r) : Prove F A (r+3) := by
  obtain ⟨C,c,i,p⟩ := pattern s sat a full four u v ne true true
  obtain ⟨D,d,j,q⟩ := pattern s sat a full four u v ne true false
  obtain ⟨E,e,m,t⟩ := pattern s sat a full four u v ne false true
  obtain ⟨G,g,o,w⟩ := pattern s sat a full four u v ne false false
  let R := resolve C D y
  let S := resolve E G y
  let T := resolve R S x
  have line : Derive F (T :: S :: R :: F) 3 0 := by
    have r := Derive.start.res c d p q
    have z := r.res (List.mem_cons_of_mem _ e) (List.mem_cons_of_mem _ g) t w
    exact z.res (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      (Or.inl ⟨i,by simp [ne]⟩) (Or.inl ⟨m,by simp⟩)
  have shape : Problem (T :: dropLit F l) A ((L.erase x).erase y) := by
    apply collapse s sat a full four u v ne
    intro b h
    rcases h with ⟨z,f⟩ | ⟨z,f⟩
    · obtain ⟨ny,k⟩ := peel (s.live C c) (s.live D d) p q z
      rcases k with k | k
      · exact ⟨outside s c i k f,ny,C,c,u.hit c i,k⟩
      exact ⟨outside s d j k f,ny,D,d,u.hit d j,k⟩
    · obtain ⟨ny,k⟩ := peel (s.live E e) (s.live G g) t w z
      rcases k with k | k
      · exact ⟨outside s e m k f,ny,E,e,u.hit e m,k⟩
      exact ⟨outside s g o k f,ny,G,g,u.hit g o,k⟩
  have sub : T :: dropLit F l ⊆ T :: S :: R :: F :=
    List.cons_subset_cons _ (List.subset_cons_of_subset _ (List.subset_cons_of_subset _ drop_sub))
  have b : y ∈ L.erase x := (List.mem_erase_of_ne (Ne.symm ne)).mpr v.mem
  obtain ⟨J,cost,X,proof,mem,z,h⟩ := ih shape sub
    (by rw [List.length_erase_of_mem b,List.length_erase_of_mem u.mem]; omega)
    (by have := freq_add F l; rw [List.length_cons]; omega)
  exact ⟨J,3+cost,X,line.trans proof,mem,z,by omega⟩

end Lost

/-- Unless the preceding reduction is possible, all but at most one
of the other variables stay active. -/
theorem Core.four_project (s : Core F A L) (sat : Saturated F A L) (a : l.1 ∈ L)
    (full : Full F L) (four : freq F l = 4) {r}
    (ih : Solves (L.length-2) (F.length-3) r) :
    Prove F A (r+3) ∨ ∃ K, Core (dropLit F l) (add (flip l) A) K ∧
      (K.length = L.length-1 ∨ K.length = L.length-2) := by
  let T := L.erase l.1
  have t := s.toProblem.set a
  obtain ⟨K,_,le,g⟩ := Core.project t (sat l a)
  have size : T.length = L.length-1 := List.length_erase_of_mem a
  change K.length ≤ T.length at le
  by_cases enough : T.length ≤ K.length+1
  · exact Or.inr ⟨K,g,by omega⟩
  have find (U : List Nat) (len : U.length < T.length) : ∃ i ∈ T, i ∉ U := by
    apply byContradiction
    intro no
    have := t.nd.length_le_of_subset (l₂ := U)
      (fun {_} h => byContradiction fun n => no ⟨_,h,n⟩)
    exact Nat.not_lt_of_ge this len
  have lost {i} (m : i ∈ T) (n : i ∉ K) : Lost F L l i := by
    refine ⟨List.mem_of_mem_erase m,?_,?_⟩
    · rintro rfl; exact s.nd.not_mem_erase m
    rintro ⟨C,c,b,p⟩
    exact n ((g.scope C c _ p).resolve_left (t.free _ m _))
  obtain ⟨x,b,w⟩ := find K (by omega)
  obtain ⟨y,d,z⟩ := find (x :: K) (by rw [List.length_cons]; omega)
  simp only [List.mem_cons,not_or] at z
  exact Or.inl (Lost.solve s sat a full four (lost b w) (lost d z.2) (Ne.symm z.1) ih)

end Beavers.Small
