import Beavers.Budget

/-! Fix some variables to either truth value. A marked clause is satisfied by the restriction.
We track two costs simultaneously. Resolutions with no marked parent
suffice for the restricted formula. The other resolutions pay for the
marked inputs that the original proof needs. -/
namespace Beavers.Restriction
open Classical

abbrev Partial := Nat → Option Bool
def On (v : Partial) (l : Lit) := v l.1 = some l.2
def Mark (v : Partial) (C : Clause) := ∃ l, On v l ∧ C l
noncomputable def marked (v : Partial) (L : CNF) := L.filter fun C => decide (Mark v C)

@[simp] theorem mem_marked {C v L} : C ∈ marked v L ↔ C ∈ L ∧ Mark v C := by
  simp [marked]

def Supports (F G : CNF) (v w : Partial) (t : Nat) :=
  ∀ L : CNF, L ⊆ G → ∃ S : CNF, S ⊆ F ∧
    (marked v S).length ≤ (marked w L).length + t ∧
    ∀ a, Models a S → ∃ b, Models b L

def Sim (G H : CNF) (w : Partial) :=
  (∀ i, Uses H i → Uses G i) ∧
  ∀ C ∈ G, ¬ Mark w C → ∃ D ∈ H, ∀ l, D l → C l ∧ w l.1 = none

private theorem mark_right {w D i} (C) (n : ¬ Mark w (resolve C D i)) (h : Mark w D) :
    w i = some false := by
  obtain ⟨j,a,p⟩ := h
  by_cases eq : j = (i,false)
  · subst j; exact a
  exact False.elim (n ⟨j,a,Or.inr ⟨p,eq⟩⟩)

private theorem mark_left {w C i} (D) (n : ¬ Mark w (resolve C D i)) (h : Mark w C) :
    w i = some true := by
  obtain ⟨j,a,p⟩ := h
  by_cases eq : j = (i,true)
  · subst j; exact a
  exact False.elim (n ⟨j,a,Or.inl ⟨p,eq⟩⟩)

noncomputable def fee (w : Partial) (C D : Clause) : Nat :=
  if Mark w C ∨ Mark w D then 1 else 0

private theorem accounting {C D : Clause} {i w L} (a : resolve C D i ∈ L) :
    (marked w (C :: D :: L.filter (fun E => decide (E ≠ resolve C D i)))).length ≤
      (marked w L).length + fee w C D := by
  let R := resolve C D i
  let T := L.filter (fun E => decide (E ≠ R))
  have sub : (marked w T).Sublist (marked w L) := List.filter_sublist.filter _
  have lt : Mark w R → (marked w T).length < (marked w L).length := by
    intro m
    apply Nat.lt_of_not_ge
    intro ge
    have e := sub.eq_of_length_le ge
    have h : R ∈ marked w T := by rw [e]; exact mem_marked.mpr ⟨a,m⟩
    simp [T] at h
  change (marked w (C :: D :: T)).length ≤ _
  have le := sub.length_le
  have aux (E : Clause) (S : CNF) : (marked w (E :: S)).length =
      (marked w S).length + (if Mark w E then 1 else 0) := by
    by_cases h : Mark w E <;> simp [marked,h]
  rw [aux,aux]
  by_cases d : Mark w D
  · by_cases c : Mark w C
    · have h : Mark w R := by
        apply byContradiction
        intro n
        have a := mark_left D n c
        have b := mark_right C n d
        rw [a] at b; contradiction
      have := lt h
      simp [fee,c,d]; omega
    simp [fee,c,d]; omega
  · by_cases c : Mark w C <;> simp [fee,d,c] <;> omega

theorem Supports.res {F G v w t C D i} (s : Supports F G v w t) (c : C ∈ G) (d : D ∈ G) :
    Supports F (resolve C D i :: G) v w (t + fee w C D) := by
  intro L sub
  let R := resolve C D i
  by_cases hr : R ∈ L
  · let T := L.filter (fun A => decide (A ≠ R))
    have ht : T ⊆ G := by
      intro A ha
      obtain ⟨a,b⟩ := List.mem_filter.mp ha
      exact (List.mem_cons.mp (sub a)).resolve_left (of_decide_eq_true b)
    obtain ⟨S,j,k,f⟩ := s (C :: D :: T) (by simp [List.cons_subset,c,d,ht])
    have cost : (marked w (C :: D :: T)).length ≤ (marked w L).length + fee w C D :=
      accounting hr
    refine ⟨S,j,by omega,fun a ha => ?_⟩
    obtain ⟨b,m⟩ := f a ha
    refine ⟨b,fun E e => ?_⟩
    by_cases eq : E = R
    · rw [eq]; exact sat_resolve i (m C (by simp)) (m D (by simp))
    · exact m E (by simp [T,e,eq])
  · obtain ⟨S,j,k,f⟩ := s L (by
      intro A a
      exact (List.mem_cons.mp (sub a)).resolve_left (by rintro rfl; exact hr a))
    exact ⟨S,j,by omega,f⟩

noncomputable def forced (w : Partial) (x y : Lit) : Option Bool :=
  if On w x ∨ On w y then some true else
  if On w (negate x) ∧ On w (negate y) then some false else none

noncomputable def update (w : Partial) (x y : Lit) (z : Nat) : Partial :=
  fun i => if i = z then forced w x y else w i

private theorem update_on {w x y} {l : Lit} {z} (ne : l.1 ≠ z) :
    On (update w x y z) l ↔ On w l := by simp [On,update,ne]

private theorem filter_mono {p q : Clause → Bool} {L : CNF} (h : ∀ C, p C → q C) :
    (L.filter p).Sublist (L.filter q) := by
  have eq : L.filter p = (L.filter q).filter p := by
    rw [List.filter_filter]; apply List.filter_congr; intro C _
    cases a : p C
    · simp
    · simp [h C a]
  rw [eq]; exact List.filter_sublist

theorem Supports.ext {F G v w t} {x y : Lit} {z} (s : Supports F G v w t)
    (fresh : ¬ Uses G z) (u : z ≠ x.1) (q : z ≠ y.1) :
    Supports F (gates x y z ++ G) v (update w x y z) t := by
  intro L sub
  let T := L.filter (fun C => decide (C ∈ G))
  obtain ⟨S,j,k,f⟩ := s T (fun _ a => of_decide_eq_true (List.mem_filter.mp a).2)
  have le : (marked w T).length ≤ (marked (update w x y z) L).length := by
    unfold marked T
    rw [List.filter_filter]
    apply List.Sublist.length_le
    apply filter_mono
    intro C h
    simp at h
    obtain ⟨⟨i,e,p⟩,c⟩ := h
    have ne : i.1 ≠ z := fun eq => fresh ⟨C,c,i.2,by rw [← eq]; exact p⟩
    exact decide_eq_true ⟨i,(update_on ne).mpr e,p⟩
  refine ⟨S,j,by omega,fun a ha => ?_⟩
  obtain ⟨b,m⟩ := f a ha
  refine ⟨setVar b z (litVal b x || litVal b y),fun C c => ?_⟩
  rcases List.mem_append.mp (sub c) with g | g
  · exact sat_gates b u q C g
  · exact sat_set (m C (by simp [T,c,g])) (fun r h => fresh ⟨C,g,r,h⟩)

theorem Sim.res {G H w C D i} (s : Sim G H w) (c : C ∈ G) (d : D ∈ G) :
    ∃ J k, Derive H J k 0 ∧ Sim (resolve C D i :: G) J w ∧ k + fee w C D ≤ 1 := by
  let R := resolve C D i
  have keep (h : ¬ Mark w R → ∃ E ∈ H, ∀ l, E l → R l ∧ w l.1 = none) :
      Sim (R :: G) H w := by
    constructor
    · intro j a
      obtain ⟨E,e,t⟩ := s.1 j a
      exact ⟨E,List.mem_cons_of_mem _ e,t⟩
    · intro E e
      rcases List.mem_cons.mp e with rfl | e
      · exact h
      · exact s.2 E e
  have le : 0 + fee w C D ≤ 1 := by unfold fee; split <;> decide
  by_cases red : Mark w R
  · exact ⟨H,0,.start,keep (fun n => False.elim (n red)),le⟩
  by_cases nd : Mark w D
  · have wi := mark_right C red nd
    have nc : ¬ Mark w C := fun a => by have := mark_left D red a; rw [wi] at this; contradiction
    obtain ⟨X,x,a⟩ := s.2 C c nc
    have px : ¬ X (i,true) := fun p => by
      have m : w i = none := (a _ p).2
      rw [wi] at m; contradiction
    exact ⟨H,0,.start,keep (fun _ => ⟨X,x,fun l h =>
      ⟨Or.inl ⟨(a l h).1,by rintro rfl; contradiction⟩,(a l h).2⟩⟩),le⟩
  obtain ⟨Y,y,b⟩ := s.2 D d nd
  by_cases py : Y (i,false)
  · have wi : w i = none := (b _ py).2
    have nc : ¬ Mark w C := fun a => by have := mark_left D red a; simp_all
    obtain ⟨X,x,a⟩ := s.2 C c nc
    by_cases px : X (i,true)
    · refine ⟨_,_,Derive.start.res x y px py,⟨?_,?_⟩,by simp [fee,nc,nd]⟩
      · rintro j ⟨E,e,t,p⟩
        rcases List.mem_cons.mp e with rfl | e
        · refine ⟨R,List.mem_cons_self,t,?_⟩
          rcases p with ⟨h,n⟩ | ⟨h,n⟩
          · exact Or.inl ⟨(a _ h).1,n⟩
          · exact Or.inr ⟨(b _ h).1,n⟩
        · obtain ⟨Z,z,m⟩ := s.1 j ⟨E,e,t,p⟩
          exact ⟨Z,List.mem_cons_of_mem _ z,m⟩
      · intro E e n
        rcases List.mem_cons.mp e with rfl | e
        · refine ⟨_,List.mem_cons_self,?_⟩
          rintro l (⟨h,t⟩ | ⟨h,t⟩)
          · exact ⟨Or.inl ⟨(a l h).1,t⟩,(a l h).2⟩
          · exact ⟨Or.inr ⟨(b l h).1,t⟩,(b l h).2⟩
        · obtain ⟨Z,z,m⟩ := s.2 E e n
          exact ⟨Z,List.mem_cons_of_mem _ z,m⟩
    · exact ⟨H,0,.start,keep (fun _ => ⟨X,x,fun l h =>
        ⟨Or.inl ⟨(a l h).1,by rintro rfl; contradiction⟩,(a l h).2⟩⟩),le⟩
  · exact ⟨H,0,.start,keep (fun _ => ⟨Y,y,fun l h =>
      ⟨Or.inr ⟨(b l h).1,by rintro rfl; contradiction⟩,(b l h).2⟩⟩),le⟩

private theorem free {w x} (p : ¬ On w x) (q : ¬ On w (negate x)) : w x.1 = none := by
  cases h : w x.1 with
  | none => rfl
  | some b =>
    by_cases eq : b = x.2
    · exact False.elim (p (h.trans (congrArg some eq)))
    exact False.elim (q (h.trans (congrArg some (Bool.eq_not_of_ne eq))))

/-- With one input fixed false, the other input can be copied by
using it twice. A forced gate needs no introduction. -/
theorem Sim.ext {G H w} {x y : Lit} {z} (s : Sim G H w) (fresh : ¬ Uses G z) (u : z ≠ x.1) (q : z ≠ y.1) :
    ∃ J k, Derive H J 0 k ∧ Sim (gates x y z ++ G) J (update w x y z) ∧ k ≤ 1 := by
  let v := update w x y z
  have same {C} (c : C ∈ G) {l} (p : C l) : v l.1 = w l.1 := by
    have ne : l.1 ≠ z := fun eq => fresh ⟨C,c,l.2,by rw [← eq]; exact p⟩
    simp [v,update,ne]
  have old {C} (c : C ∈ G) (n : ¬ Mark v C) :
      ∃ D ∈ H, ∀ l, D l → C l ∧ v l.1 = none := by
    have h : ¬ Mark w C := by
      rintro ⟨i,a,b⟩
      exact n ⟨i,(same c b).trans a,b⟩
    obtain ⟨D,d,t⟩ := s.2 C c h
    exact ⟨D,d,fun l p => ⟨(t l p).1,(same c (t l p).1).trans (t l p).2⟩⟩
  have fixed (all : ∀ C ∈ gates x y z, Mark v C) :
      ∃ J k, Derive H J 0 k ∧ Sim (gates x y z ++ G) J v ∧ k ≤ 1 := by
    refine ⟨H,0,.start,⟨?_,?_⟩,by decide⟩
    · intro i p
      obtain ⟨C,c,h⟩ := s.1 i p
      exact ⟨C,List.mem_append_right _ c,h⟩
    intro C c no
    rcases List.mem_append.mp c with g | g
    · exact False.elim (no (all _ g))
    exact old g no
  by_cases a : On w x ∨ On w y
  · apply fixed
    intro C c
    have vz : On v (z,true) := by change v z = some true; simp [v,update,forced,a]
    simp [gates] at c
    rcases c with rfl | rfl | rfl
    · rcases a with h | h
      · exact ⟨x,(update_on (Ne.symm u)).mpr h,by simp [clause]⟩
      exact ⟨y,(update_on (Ne.symm q)).mpr h,by simp [clause]⟩
    · exact ⟨_,vz,by simp [clause]⟩
    exact ⟨_,vz,by simp [clause]⟩
  have nx := (not_or.mp a).1
  have ny := (not_or.mp a).2
  have ox : On w (negate x) → On v (negate x) :=
    (update_on (l := negate x) (Ne.symm u)).mpr
  have oy : On w (negate y) → On v (negate y) :=
    (update_on (l := negate y) (Ne.symm q)).mpr
  by_cases b : On w (negate x) ∧ On w (negate y)
  · apply fixed
    intro C c
    have vz : On v (z,false) := by change v z = some false; simp [v,update,forced,a,b]
    simp [gates] at c
    rcases c with rfl | rfl | rfl
    · exact ⟨_,vz,by simp [clause]⟩
    · exact ⟨_,ox b.1,by simp [clause]⟩
    exact ⟨_,oy b.2,by simp [clause]⟩
  let X := if On w (negate x) then y else x
  let Y := if On w (negate y) then x else y
  have gx : X = x ∨ X = y := by unfold X; split <;> simp
  have gy : Y = x ∨ Y = y := by unfold Y; split <;> simp
  have ux : z ≠ X.1 := gx.elim (fun h => h.symm ▸ u) (fun h => h.symm ▸ q)
  have uy : z ≠ Y.1 := gy.elim (fun h => h.symm ▸ u) (fun h => h.symm ▸ q)
  have vx : v X.1 = none := by
    simp only [v,update,Ne.symm ux,↓reduceIte]
    unfold X; split
    · exact free ny (fun j => b ⟨by assumption,j⟩)
    exact free nx (by assumption)
  have vy : v Y.1 = none := by
    simp only [v,update,Ne.symm uy,↓reduceIte]
    unfold Y; split
    · exact free nx (fun j => b ⟨j,by assumption⟩)
    exact free ny (by assumption)
  have vz : v z = none := by simp [v,update,forced,a,b]
  refine ⟨_,_,Derive.start.ext X Y z (fun h => fresh (s.1 _ h)) ux uy,⟨?_,?_⟩,by decide⟩
  · rintro i ⟨C,c,t,h⟩
    rcases List.mem_append.mp c with g | g
    · have used : i = z ∨ i = x.1 ∨ i = y.1 := by
        simp [gates] at g
        rcases g with rfl | rfl | rfl <;> simp [clause,negate] at h <;> grind
      rcases used with rfl | rfl | rfl
      · exact ⟨_,List.mem_append_left _ List.mem_cons_self,false,by simp [clause]⟩
      · exact ⟨_,List.mem_append_left _ List.mem_cons_self,x.2,by simp [clause]⟩
      exact ⟨_,List.mem_append_left _ List.mem_cons_self,y.2,by simp [clause]⟩
    obtain ⟨D,d,p⟩ := s.1 i ⟨C,g,t,h⟩
    exact ⟨D,List.mem_append_right _ d,p⟩
  intro C c no
  rcases List.mem_append.mp c with g | g
  · simp [gates] at g
    rcases g with rfl | rfl | rfl
    · refine ⟨clause [(z,false),X,Y],List.mem_append_left _ List.mem_cons_self,?_⟩
      intro l p; simp [clause] at p ⊢
      rcases p with rfl | rfl | rfl <;> grind
    · have eq : X = x := ite_eq_right (fun h => no ⟨_,ox h,by simp [clause]⟩)
      refine ⟨clause [(z,true),negate X],List.mem_append_left _ (by simp [gates]),?_⟩
      intro l p; simp [clause] at p
      rcases p with rfl | rfl
      · exact ⟨by simp [clause],vz⟩
      exact ⟨by simp [clause,eq],vx⟩
    have eq : Y = y := ite_eq_right (fun h => no ⟨_,oy h,by simp [clause]⟩)
    refine ⟨clause [(z,true),negate Y],List.mem_append_left _ (by simp [gates]),?_⟩
    intro l p; simp [clause] at p
    rcases p with rfl | rfl
    · exact ⟨by simp [clause],vz⟩
    exact ⟨by simp [clause,eq],vy⟩
  obtain ⟨D,d,h⟩ := old g no
  exact ⟨D,List.mem_append_right _ d,h⟩

theorem simulate {F G H r e v} (d : Derive F G r e) (s : Sim F H v) :
    ∃ J w a b t, Derive H J a b ∧ Sim G J w ∧ Supports F G v w t ∧ a+b+t ≤ r+e := by
  induction d with
  | start =>
    exact ⟨H,v,0,0,0,.start,s,fun L h => ⟨L,h,by omega,fun x m => ⟨x,m⟩⟩,by omega⟩
  | @res G r e C D i _ c g _ _ ih =>
    obtain ⟨J,w,a,b,t,p,h,u,l⟩ := ih
    obtain ⟨K,k,q,f,z⟩ := h.res (i := i) c g
    exact ⟨K,w,_,_,_,p.trans q,f,u.res c g,by omega⟩
  | ext x y z _ f u t ih =>
    obtain ⟨J,w,a,b,m,p,h,g,l⟩ := ih
    obtain ⟨K,k,q,j,i⟩ := h.ext f u t
    exact ⟨K,_,_,_,_,p.trans q,j,g.ext f u t,by omega⟩

theorem restrict {F H v k} (p : Refutes F k) (s : Sim F H v) :
    ∃ S : CNF, S ⊆ F ∧ Unsat S ∧ ∃ j, Refutes H j ∧ j + (marked v S).length ≤ k := by
  obtain ⟨G,r,e,d,a,l⟩ := p
  obtain ⟨J,w,i,b,t,q,h,g,z⟩ := simulate d s
  obtain ⟨S,sub,le,m⟩ := g [empty] (by simpa)
  have nope (x) : ¬ Mark x empty := by simp [Mark,empty]
  simp [marked,nope] at le
  have n : Unsat S := by
    intro x u
    obtain ⟨y,f⟩ := m x u
    obtain ⟨_,bad,_⟩ := f empty (by simp)
    exact bad
  obtain ⟨C,c,hc⟩ := h.2 empty a (nope w)
  have eq : C = empty := funext fun l => propext ⟨fun p' => (hc l p').1,False.elim⟩
  subst C
  exact ⟨S,sub,n,i+b,⟨J,i,b,q,c,by omega⟩,by unfold marked; omega⟩

def selector (n : Nat) : Partial := fun i => if i = n then some true else none

theorem join_sim {F H : CNF} {n} (b : Bounded H n) : Sim (join n F H) H (selector n) := by
  constructor
  · rintro i ⟨C,c,t,h⟩
    exact ⟨add (n,false) C,List.mem_append_right _ (List.mem_map_of_mem c),t,Or.inr h⟩
  · intro C c no
    rcases List.mem_append.mp c with m | m
    · obtain ⟨D,_,rfl⟩ := List.mem_map.mp m
      exact False.elim (no ⟨(n,true),by simp [On,selector],Or.inl rfl⟩)
    · obtain ⟨D,d,rfl⟩ := List.mem_map.mp m
      refine ⟨D,d,?_⟩
      rintro ⟨i,t⟩ p
      have ne := Nat.ne_of_lt (b i ⟨D,d,t,p⟩)
      exact ⟨Or.inr p,by simp [selector,ne]⟩

theorem joined_cost {F H n j k} (f : Hard F n) (b : Bounded H n) (h : Minimum H j)
    (p : Refutes (join n F H) k) : j + F.length ≤ k := by
  obtain ⟨S,s,u,t,r,l⟩ := restrict p (join_sim b)
  have sub : F.map (add (n,true)) ⊆ marked (selector n) S := by
    intro C c
    obtain ⟨D,d,rfl⟩ := List.mem_map.mp c
    refine mem_marked.mpr ⟨?_,(n,true),by simp [On,selector],Or.inl rfl⟩
    apply byContradiction
    intro ne
    obtain ⟨v,m⟩ := f.essential D d
    apply u (setVar v n false)
    intro E e
    rcases List.mem_append.mp (s e) with y | y
    · obtain ⟨X,x,rfl⟩ := List.mem_map.mp y
      obtain ⟨i,a,g⟩ := sat_set (b := false) (m X x (by rintro rfl; contradiction)) (f.bound.absent x)
      exact ⟨i,Or.inr a,g⟩
    · obtain ⟨X,_,rfl⟩ := List.mem_map.mp y
      exact ⟨(n,false),Or.inl rfl,by simp [setVar]⟩
  have count := (nodup_add f true).length_le_of_subset sub
  rw [List.length_map] at count
  have := h.2 t r
  omega

end Beavers.Restriction

namespace Beavers.Budget

/-- Add one selector variable and k clauses, increasing the minimum
refutation cost by at least k. -/
theorem B_lift {n m k : Nat} (hm : 0 < m) (hk : k ≤ 2^n) :
    B n m + k ≤ B (n+1) (m+k) := by
  by_cases z : k = 0
  · subst k; exact B_mono (by omega) (by omega)
  obtain ⟨F,f,l⟩ := hard_exists n k (by omega) hk
  obtain ⟨H,⟨b,a,u⟩,h⟩ := (max_min n m hm).1
  have e : Eligible (n+1) (m+k) (join n F H) :=
    ⟨join_bound f.bound b,by simp [join,l]; omega,join_unsat f.unsat u⟩
  have := Restriction.joined_cost f b h ((B_spec _ _).1 _ e)
  omega

/-- An iterated lift can use any number of extra clauses up to
the difference of the two cube sizes. -/
theorem B_extend {n m N k : Nat} (hm : 0 < m) (hn : n ≤ N)
    (hk : 2^n + k ≤ 2^N) : B n m + k ≤ B N (m+k) := by
  induction hn generalizing k with
  | refl => have : k = 0 := by omega
            simp [this]
  | @step N h ih =>
    rw [Nat.pow_succ] at hk
    have le : 2^n ≤ 2^N := Nat.pow_le_pow_right (by decide) h
    let j := min k (2^N)
    have a := ih (k := k-j) (by unfold j; omega)
    have b := B_lift (n := N) (m := m+(k-j)) (by omega) (k := j) (by unfold j; omega)
    have eq : m+(k-j)+j = m+k := by unfold j; omega
    rw [eq] at b
    change B n m + k ≤ B (N+1) (m+k)
    have : j ≤ k := Nat.min_le_left _ _
    omega

end Beavers.Budget

namespace Beavers

/-- Each new selector must actually occur, so both sides are nonempty. -/
theorem B_lift {n m k : Nat} (ok : feasible n m) (pos : 1 ≤ k) (hk : k ≤ 2^n) :
    B n m + k ≤ B (n+1) (m+k) := by
  obtain ⟨F,f,l⟩ := hard_exists n k pos hk
  obtain ⟨H,e,h⟩ := (max_min n m ok).1
  have t := Restriction.joined_cost f e.bound h ((B_spec _ _).1 _ (e.join f l))
  rwa [l] at t

/-- Each additional variable needs at least one additional clause.
The maximum number we can add is the difference of the cube sizes. -/
theorem B_extend {n m N k : Nat} (ok : feasible n m) (hn : n ≤ N)
    (lo : N-n ≤ k) (hi : 2^n + k ≤ 2^N) : B n m + k ≤ B N (m+k) := by
  induction hn generalizing k with
  | refl => have : k = 0 := by omega
            simp [this]
  | @step N h ih =>
    rw [Nat.pow_succ] at hi
    have le : 2^n + (N-n) ≤ 2^N := by
      clear hi lo ih
      induction h with
      | refl => simp
      | @step a h ih =>
        rw [Nat.pow_succ]; have := Nat.two_pow_pos a; omega
    let j := min (k-(N-n)) (2^N)
    change n ≤ N at h
    have enough : (N-n)+1 ≤ k := by omega
    have one : 1 ≤ j := by have := Nat.two_pow_pos N; unfold j; omega
    have prev := ih (k := k-j) (by unfold j; omega) (by unfold j; omega)
    have v : feasible N (m+(k-j)) := by simp [feasible] at ok ⊢; unfold j; omega
    have add := B_lift v one (Nat.min_le_right _ _)
    have eq : m+(k-j)+j = m+k := by unfold j; omega
    rw [eq] at add
    change B n m + k ≤ B (N+1) (m+k)
    omega

end Beavers
