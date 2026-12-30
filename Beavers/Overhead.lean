import Beavers.Packing
import Beavers.Upper

/-! Any ER proof either admits an ordinary refutation at no greater cost or
costs at least four more than the input-core bound. An essential extension
needs all three gate clauses. If one is absent from the proof, substitute
one of its inputs or the constant true for the fresh output. -/
namespace Beavers
open Classical

/-- A clause is tautological or is weakened from an available line. -/
def Holds (G : CNF) (A : Clause) :=
  (∃ i, A (i,true) ∧ A (i,false)) ∨ ∃ C ∈ G, ∀ l, C l → A l

theorem Holds.mono {G A B} (h : Holds G A) (s : ∀ l, A l → B l) : Holds G B := by
  rcases h with ⟨i,p,q⟩ | ⟨C,c,t⟩
  · exact Or.inl ⟨i,s _ p,s _ q⟩
  · exact Or.inr ⟨C,c,fun l p => s l (t l p)⟩

theorem Holds.grow {G A H} (h : Holds G A) (s : G ⊆ H) : Holds H A := by
  rcases h with p | ⟨C,c,t⟩
  · exact Or.inl p
  · exact Or.inr ⟨C,s c,t⟩

theorem simulate_step {G A B R i} (a : Holds G A) (b : Holds G B)
    (left : ∀ l, A l → l ≠ (i,true) → R l)
    (right : ∀ l, B l → l ≠ (i,false) → R l) :
    ∃ J t, Derive G J t 0 ∧ Holds J R ∧ t ≤ 1 := by
  have stay (p : Holds G R) : ∃ J t, Derive G J t 0 ∧ Holds J R ∧ t ≤ 1 :=
    ⟨G,0,.start,p,by decide⟩
  have useB (p : R (i,false)) := stay (b.mono (by
    intro l h
    by_cases eq : l = (i,false)
    · exact eq.symm ▸ p
    · exact right l h eq))
  have useA (p : R (i,true)) := stay (a.mono (by
    intro l h
    by_cases eq : l = (i,true)
    · exact eq.symm ▸ p
    · exact left l h eq))
  rcases a with ⟨j,p,q⟩ | ⟨C,c,u⟩
  · by_cases eq : j = i
    · subst j; exact useB (left _ q (by simp))
    · exact stay (Or.inl ⟨j,left _ p (by simp [eq]),left _ q (by simp)⟩)
  rcases b with ⟨j,p,q⟩ | ⟨D,d,v⟩
  · by_cases eq : j = i
    · subst j; exact useA (right _ p (by simp))
    · exact stay (Or.inl ⟨j,right _ p (by simp),right _ q (by simp [eq])⟩)
  by_cases p : C (i,true)
  · by_cases q : D (i,false)
    · refine ⟨_,_,Derive.start.res c d p q,Or.inr ⟨_,List.mem_cons_self,?_⟩,by decide⟩
      rintro l (⟨t,n⟩ | ⟨t,n⟩)
      · exact left l (u l t) n
      · exact right l (v l t) n
    · exact stay (Or.inr ⟨D,d,fun l t => right l (v l t) (by rintro rfl; contradiction)⟩)
  · exact stay (Or.inr ⟨C,c,fun l t => left l (u l t) (by rintro rfl; contradiction)⟩)

private def imageOf (f : Lit → Clause) (C : Clause) : Clause :=
  fun l => ∃ j, C j ∧ f j l

private theorem signed_step {G A B R} {j : Lit} (a : Holds G A) (b : Holds G B)
    (left : ∀ l, A l → l ≠ j → R l)
    (right : ∀ l, B l → l ≠ negate j → R l) :
    ∃ J t, Derive G J t 0 ∧ Holds J R ∧ t ≤ 1 := by
  obtain ⟨i,p⟩ := j
  cases p
  · exact simulate_step b a right left
  exact simulate_step a b left right

private theorem replay {F G H r} (d : Derive F G r 0) (f : Lit → Clause)
    (base : ∀ C ∈ F, Holds H (imageOf f C))
    (ok : ∀ i, (∃ j : Lit, ∀ b l, f (i,b) l → l = (if b then j else negate j)) ∨ ∀ l, ¬ f (i,false) l) :
    ∃ J a, Derive H J a 0 ∧ (∀ C ∈ G, Holds J (imageOf f C)) ∧ a ≤ r := by
  generalize he : 0 = e at d
  induction d with
  | start => exact ⟨_,_,.start,base,by omega⟩
  | ext => contradiction
  | @res K k _ C D i _ c b _ _ ih =>
    obtain ⟨J,a,t,s,u⟩ := ih he
    have next : ∃ M j, Derive J M j 0 ∧ Holds M (imageOf f (resolve C D i)) ∧ j ≤ 1 := by
      rcases ok i with ⟨j,p⟩ | p
      · apply signed_step (j := j) (s C c) (s D b)
        · rintro l ⟨x,g,q⟩ ne
          exact ⟨x,Or.inl ⟨g,by rintro rfl; exact ne (p true l q)⟩,q⟩
        · rintro l ⟨x,g,q⟩ ne
          exact ⟨x,Or.inr ⟨g,by rintro rfl; exact ne (p false l q)⟩,q⟩
      · refine ⟨J,0,.start,(s D b).mono ?_,by decide⟩
        rintro l ⟨x,g,q⟩
        exact ⟨x,Or.inr ⟨g,by rintro rfl; exact p l q⟩,q⟩
    obtain ⟨M,j,d',w,g⟩ := next
    refine ⟨_,_,t.trans d',?_,by omega⟩
    intro X m
    rcases List.mem_cons.mp m with rfl | m
    · exact w
    · exact (s X m).grow d'.subset

private theorem replay_empty {F G H r} (d : Derive F G r 0) (a : empty ∈ G) (f : Lit → Clause)
    (base : ∀ C ∈ F, Holds H (imageOf f C))
    (ok : ∀ i, (∃ j : Lit, ∀ b l, f (i,b) l → l = (if b then j else negate j)) ∨ ∀ l, ¬ f (i,false) l) :
    Prove H empty r := by
  obtain ⟨J,t,p,h,l⟩ := replay d f base ok
  have eq : imageOf f empty = empty := by funext l; simp [imageOf,empty]
  have z := h empty a
  rw [eq] at z
  rcases z with ⟨_,n,_⟩ | ⟨C,c,s⟩
  · exact False.elim n
  · exact ⟨J,t,C,p,c,s,l⟩

/-- A tautological first line can be omitted from an ordinary proof.
A later use of that line can be replaced by a subclause. -/
theorem drop_taut {F G C r} (d : Derive (C :: F) G r 0) (a : empty ∈ G)
    (h : ∃ i, C (i,true) ∧ C (i,false)) : Prove F empty r := by
  apply replay_empty d a (fun j l => j = l)
  · intro D m
    rcases List.mem_cons.mp m with rfl | m
    · obtain ⟨i,p,q⟩ := h
      exact Or.inl ⟨i,⟨_,p,rfl⟩,⟨_,q,rfl⟩⟩
    · exact Or.inr ⟨D,m,fun l p => ⟨l,p,rfl⟩⟩
  · exact fun i => Or.inl ⟨(i,true),by intro b l e; cases b <;> exact e.symm⟩

theorem no_gate {H S G r} {x y : Lit} {z} (d : Derive S G r 0) (a : empty ∈ G)
    (sub : S ⊆ gates x y z ++ H) (fresh : ¬ Uses H z) (u : z ≠ x.1) (v : z ≠ y.1)
    (no : ¬ Prove H empty r) : (gates x y z).Nodup ∧ gates x y z ⊆ S := by
  let A := clause [(z,false),x,y]
  let X := clause [(z,true),negate x]
  let Y := clause [(z,true),negate y]
  have split (C) (m : C ∈ S) : C = A ∨ C = X ∨ C = Y ∨ C ∈ H := by
    simpa [gates,A,X,Y] using sub m
  have main : A ∈ S := by
    apply byContradiction
    intro n
    apply no
    let f := fun j : Lit => fun l : Lit => (j.1 = z ∧ j.2 = true) ∨ (j.1 ≠ z ∧ j = l)
    apply replay_empty d a f
    · intro C c
      have t (p : C (z,true)) : Holds H (imageOf f C) :=
        Or.inl ⟨z,⟨_,p,Or.inl ⟨rfl,rfl⟩⟩,⟨_,p,Or.inl ⟨rfl,rfl⟩⟩⟩
      rcases split C c with rfl | rfl | rfl | m
      · contradiction
      · exact t (by simp [X,clause])
      · exact t (by simp [Y,clause])
      · exact Or.inr ⟨C,m,fun l p => ⟨l,p,Or.inr ⟨fun e => fresh ⟨C,m,l.2,by rw [← e]; exact p⟩,rfl⟩⟩⟩
    · intro i
      by_cases e : i = z
      · exact Or.inr (by simp [f,e])
      · exact Or.inl ⟨(i,true),by intro b; cases b <;> simp [f,e,negate]⟩
  have taut {C} {j : Lit} (p : C j) (q : C (negate j)) : Holds H C := by
    obtain ⟨i,b⟩ := j
    cases b
    · exact Or.inl ⟨i,q,p⟩
    exact Or.inl ⟨i,p,q⟩
  have both (j : Lit) (hj : j = x ∨ j = y) :
      ∃ C ∈ S, (C = X ∧ j ≠ x) ∨ (C = Y ∧ j ≠ y) := by
    apply byContradiction
    intro n
    apply no
    let f := fun p : Lit => fun l : Lit => l = if p.1 = z then (if p.2 then j else negate j) else p
    apply replay_empty d a f
    · intro C c
      rcases split C c with h | h | h | m
      · rw [h]
        have ne : j.1 ≠ z := by rcases hj with rfl | rfl; exact Ne.symm u; exact Ne.symm v
        exact taut (j := j) ⟨j,by rcases hj with rfl | rfl <;> simp [A,clause],by simp [f,ne]⟩
          ⟨(z,false),by simp [A,clause],by simp [f]⟩
      · have : j = x := byContradiction fun ne => n ⟨C,c,Or.inl ⟨h,ne⟩⟩
        rw [h]; subst j
        exact taut (j := x) ⟨(z,true),by simp [X,clause],by simp [f]⟩
          ⟨negate x,by simp [X,clause],by simp [f,negate,Ne.symm u]⟩
      · have : j = y := byContradiction fun ne => n ⟨C,c,Or.inr ⟨h,ne⟩⟩
        rw [h]; subst j
        exact taut (j := y) ⟨(z,true),by simp [Y,clause],by simp [f]⟩
          ⟨negate y,by simp [Y,clause],by simp [f,negate,Ne.symm v]⟩
      · refine Or.inr ⟨C,m,fun l p => ⟨l,p,?_⟩⟩
        have ne : l.1 ≠ z := fun e => fresh ⟨C,m,l.2,by rw [← e]; exact p⟩
        simp [f,ne]
    · exact fun i => Or.inl ⟨if i = z then j else (i,true),by intro b; cases b <;> simp [f,negate]; grind⟩
  obtain ⟨_,c,h⟩ := both x (Or.inl rfl)
  obtain ⟨_,b,g⟩ := both y (Or.inr rfl)
  simp at h g
  obtain ⟨rfl,ne⟩ := h
  obtain ⟨rfl,_⟩ := g
  have ax : A ≠ X := fun e => by have := congrFun e (z,false); simp [A,X,clause,u,negate] at this
  have ay : A ≠ Y := fun e => by have := congrFun e (z,false); simp [A,Y,clause,v,negate] at this
  have xy : X ≠ Y := by
    intro e
    have m : Y (negate x) := e ▸ (show X (negate x) by simp [X,clause])
    have h : negate x = negate y := (show negate x = (z,true) ∨ negate x = negate y by
      simpa [Y,clause] using m).resolve_left (fun w => u (Prod.mk.inj w.symm).1)
    exact ne (by simpa using congrArg negate h)
  change [A,X,Y].Nodup ∧ [A,X,Y] ⊆ S
  simp [ax,ay,xy,main,b,c]

theorem last_gate {F G r e} (d : Derive F G r (e+1)) :
    ∃ H a b, ∃ x y : Lit, ∃ z, Derive F H a e ∧ ¬ Uses H z ∧ z ≠ x.1 ∧ z ≠ y.1 ∧
      Derive (gates x y z ++ H) G b 0 ∧ r = a+b := by
  generalize he : e+1 = t at d
  induction d with
  | start => contradiction
  | ext x y z prev f u v _ =>
    cases Nat.succ.inj he
    exact ⟨_,_,0,x,y,z,prev,f,u,v,.start,rfl⟩
  | res _ c b p q ih =>
    obtain ⟨H,a,t,x,y,z,d,f,u,v,h,rfl⟩ := ih he
    exact ⟨H,a,t+1,x,y,z,d,f,u,v,h.res c b p q,rfl⟩

/-- Trace the requested lines back to input lines. At equality in the
support bound there are no repeated lines to merge, so a subadditive
weight cannot increase. -/
theorem replay_weight {F G r} (d : Derive F G r 0) (L : CNF) (sub : L ⊆ G)
    (w : Clause → Nat) (add : ∀ C D i, w (resolve C D i) ≤ w C + w D) :
    ∃ S : CNF, S ⊆ F ∧ S.length ≤ L.length + r ∧
      (S.length = L.length + r → (L.map w).sum ≤ (S.map w).sum) ∧
      ∃ J t, Derive S J t 0 ∧ L ⊆ J ∧ t ≤ r := by
  generalize he : 0 = e at d
  induction d generalizing L with
  | start => exact ⟨L,sub,by omega,fun _ => Nat.le_refl _,L,0,.start,List.Subset.refl _,by omega⟩
  | ext => contradiction
  | @res G r e C D i _ c b p q ih =>
    let R := resolve C D i
    by_cases hr : R ∈ L
    · let T := L.filter (fun E => decide (E ≠ R))
      have ht : T ⊆ G := by
        intro E a
        obtain ⟨m,n⟩ := List.mem_filter.mp a
        exact (List.mem_cons.mp (sub m)).resolve_left (of_decide_eq_true n)
      have lt : T.length < L.length := by
        apply Nat.lt_of_not_ge
        intro ge
        have eq : T = L := List.filter_sublist.eq_of_length_le ge
        have : R ∈ T := by rw [eq]; exact hr
        simp [T] at this
      have inc : L ⊆ R :: T := by
        intro E m
        by_cases eq : E = R <;> simp [T,m,eq]
      obtain ⟨S,h,k,wk,J,a,f,s,t⟩ := ih (C :: D :: T) (by simp [List.cons_subset,c,b,ht]) he
      simp only [List.cons_subset,List.length_cons] at s k
      refine ⟨S,h,by omega,?_,_,_,f.res s.1 s.2.1 p q,List.Subset.trans inc
        (List.cons_subset_cons _ s.2.2),by omega⟩
      intro eq
      have bound := wk (by simp only [List.length_cons]; omega)
      obtain ⟨P,Q,u⟩ := List.mem_iff_append.mp hr
      have ht : T = (P ++ Q).filter (fun E => decide (E ≠ R)) := by
        unfold T; rw [u]; simp
      have tEq : T = P ++ Q := by
        have len : (P ++ Q).length ≤ T.length := by
          simp only [u,List.length_cons,List.length_append] at eq ⊢
          omega
        rw [ht] at len ⊢
        exact List.filter_sublist.eq_of_length_le len
      have step : w R ≤ w C + w D := add _ _ _
      rw [u]
      simp only [tEq,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at bound ⊢
      omega
    · have h : L ⊆ G := fun _ a => (List.mem_cons.mp (sub a)).resolve_left
        (by rintro rfl; contradiction)
      obtain ⟨S,j,k,_,J,a,f,s,t⟩ := ih L h he
      exact ⟨S,j,by omega,by intro; omega,J,a,f,s,by omega⟩

theorem extra {F W G r e} (h : Packing F W) (d : Derive F G r e)
    (a : empty ∈ G) :
    (∃ J t, Derive F J t 0 ∧ empty ∈ J ∧ t ≤ r) ∨ (W.length+2 ≤ r ∧ 1 ≤ e) := by
  induction e generalizing G r with
  | zero => exact Or.inl ⟨_,_,d,a,by omega⟩
  | succ e ih =>
    obtain ⟨H,b,k,x,y,z,prev,f,u,v,last,rfl⟩ := last_gate d
    obtain ⟨S,sub,l,_,J,t,p,s,q⟩ := replay_weight last [empty] (by simpa)
      (fun _ => 0) (by intros; decide)
    have m := s (List.mem_cons_self (a := empty))
    by_cases simple : Prove H empty t
    · obtain ⟨M,j,C,g,c,w,le⟩ := simple
      have eq : C = empty := funext fun l => propext ⟨w l,False.elim⟩
      rcases ih (prev.trans g) (eq ▸ c) with ⟨P,i,d',a',t'⟩ | cost
      · exact Or.inl ⟨P,i,d',a',by omega⟩
      · exact Or.inr (by omega)
    obtain ⟨nd,all⟩ := no_gate p m sub f u v simple
    let T := S.filter (fun C => decide (C ∈ H))
    let U := S.filter (fun C => decide (C ∉ H))
    have gs : gates x y z ⊆ U := by
      intro C c
      refine List.mem_filter.mpr ⟨all c,decide_eq_true ?_⟩
      intro b
      apply f
      simp [gates] at c
      rcases c with rfl | rfl | rfl
      · exact ⟨_,b,false,by simp [clause]⟩
      · exact ⟨_,b,true,by simp [clause]⟩
      · exact ⟨_,b,true,by simp [clause]⟩
    have split (L : CNF) : (L.filter (fun C => decide (C ∈ H))).length +
        (L.filter (fun C => decide (C ∉ H))).length = L.length := by
      induction L with
      | nil => rfl
      | cons C L r => by_cases b : C ∈ H <;> simp [b] at r ⊢ <;> omega
    have three : 3 ≤ U.length := nd.length_le_of_subset gs
    have eq : T.length + U.length = S.length := split S
    obtain ⟨A,j,le,r⟩ := prev.support T (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
    have unsat : Unsat A := by
      intro a ha
      obtain ⟨w,g⟩ := r a ha
      apply sound (F := S) (k := t) ⟨_,_,_,p,m,by omega⟩ (setVar w z (litVal w x || litVal w y))
      intro C c
      rcases List.mem_append.mp (sub c) with i | i
      · exact sat_gates w u v C i
      · exact sat_set (g C (by simp [T,c,i])) (fun b t => f ⟨C,i,b,t⟩)
    have := h.size j unsat
    simp only [List.length_cons,List.length_nil] at l
    exact Or.inr (by omega)

theorem ordinary_or_overhead {F k W} (p : Refutes F k) (h : Packing F W) :
    (∃ G r, Derive F G r 0 ∧ empty ∈ G ∧ r ≤ k) ∨ W.length + 3 ≤ k := by
  obtain ⟨G,r,e,d,a,l⟩ := p
  rcases extra h d a with ⟨J,t,f,s,b⟩ | t
  · exact Or.inl ⟨J,t,f,s,by omega⟩
  · exact Or.inr (by omega)

end Beavers
