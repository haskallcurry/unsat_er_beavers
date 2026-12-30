import Beavers.Resolution

/-! Eliminating a signed gate from a resolution DAG.

Inlining z = x ∨ y duplicates lines containing ¬z and can take two
resolutions at a pivot on z. Alternatively first set z to false and carry
x ∨ y through the proof, then use the derived disjunction in a second
pass with z true. Each step costs at most three resolutions across the
two constructions together. -/
namespace Beavers.Eliminate
open Classical TreeGate

variable {F G H J : CNF} {x y w : Lit} {z i r : Nat} {C D A : Clause} {b : Bool}

private def inlineGate (x y w : Lit) (z : Nat) (C : Clause) : Clause :=
  fun l => (C l ∧ l.1 ≠ z) ∨ (C (z,true) ∧ pair x y l) ∨ (C (z,false) ∧ l = negate w)

private def Both (G : CNF) (x y : Lit) (z : Nat) (C : Clause) :=
  Holds G (inlineGate x y x z C) ∧ Holds G (inlineGate x y y z C)

private theorem Both.grow (h : Both G x y z C) (s : G ⊆ H) : Both H x y z C :=
  ⟨h.1.grow s,h.2.grow s⟩

private theorem signed {R : Clause} (a : Holds G C) (b : Holds G D)
    (left : ∀ l, C l → l ≠ w → R l)
    (right : ∀ l, D l → l ≠ negate w → R l) :
    ∃ J t, Derive G J t 0 ∧ Holds J R ∧ t ≤ 1 := by
  obtain ⟨i,p⟩ := w
  cases p
  · exact simulate_step b a right left
  exact simulate_step a b left right

private theorem pivot (a : Both G x y z C) (d : Both G x y z D) :
    ∃ J t, Derive G J t 0 ∧ Both J x y z (resolve C D z) ∧ t ≤ 2 := by
  by_cases nc : C (z,false)
  · have sub (w : Lit) : ∀ l, inlineGate x y w z D l → inlineGate x y w z (resolve C D z) l := by
      rintro l (⟨c,n⟩ | ⟨c,g⟩ | ⟨_,rfl⟩)
      · exact Or.inl ⟨Or.inr ⟨c,by rintro rfl; exact n rfl⟩,n⟩
      · exact Or.inr (Or.inl ⟨Or.inr ⟨c,by simp⟩,g⟩)
      · exact Or.inr (Or.inr ⟨Or.inl ⟨nc,by simp⟩,rfl⟩)
    exact ⟨_,0,.start,⟨d.1.mono (sub x),d.2.mono (sub y)⟩,by decide⟩
  by_cases pd : D (z,true)
  · have sub (w : Lit) : ∀ l, inlineGate x y w z C l → inlineGate x y w z (resolve C D z) l := by
      rintro l (⟨c,n⟩ | ⟨_,g⟩ | ⟨c,rfl⟩)
      · exact Or.inl ⟨Or.inl ⟨c,by rintro rfl; exact n rfl⟩,n⟩
      · exact Or.inr (Or.inl ⟨Or.inr ⟨pd,by simp⟩,g⟩)
      · exact Or.inr (Or.inr ⟨Or.inl ⟨c,by simp⟩,rfl⟩)
    exact ⟨_,0,.start,⟨a.1.mono (sub x),a.2.mono (sub y)⟩,by decide⟩
  let R : Clause := fun l => resolve C D z l ∧ l.1 ≠ z
  have P : Holds G (fun l => R l ∨ pair x y l) := by
    apply a.1.mono
    rintro l (⟨c,n⟩ | ⟨_,g⟩ | ⟨c,rfl⟩)
    · exact Or.inl ⟨Or.inl ⟨c,by rintro rfl; exact n rfl⟩,n⟩
    · exact Or.inr g
    · exact False.elim (nc c)
  have Q (w : Lit) (h : Holds G (inlineGate x y w z D)) : Holds G (add (negate w) R) := by
    apply h.mono
    rintro l (⟨c,n⟩ | ⟨c,g⟩ | ⟨_,rfl⟩)
    · exact Or.inr ⟨Or.inr ⟨c,by rintro rfl; exact n rfl⟩,n⟩
    · exact False.elim (pd c)
    · exact Or.inl rfl
  have step : ∃ J t, Derive G J t 0 ∧ Holds J (add y R) ∧ t ≤ 1 := by
    apply signed (w := x) P (Q x d.1)
    · rintro l (h | g) n
      · exact Or.inr h
      · exact Or.inl (g.resolve_left n)
    exact fun _ h n => Or.inr (h.resolve_left n)
  obtain ⟨J,t,f,s,u⟩ := step
  obtain ⟨K,k,g,v,h⟩ := signed (w := y) (R := R) s ((Q y d.2).grow f.subset)
    (fun _ m n => m.resolve_left n) (fun _ m n => m.resolve_left n)
  exact ⟨_,_,f.trans g,⟨v.mono (fun _ p => Or.inl p),v.mono (fun _ p => Or.inl p)⟩,by omega⟩

private theorem single (n : i ≠ z) (a : Holds G (inlineGate x y w z C))
    (d : Holds G (inlineGate x y w z D)) :
    ∃ J t, Derive G J t 0 ∧ Holds J (inlineGate x y w z (resolve C D i)) ∧ t ≤ 1 := by
  apply simulate_step (i := i) a d
  · rintro l (⟨c,u⟩ | ⟨c,g⟩ | ⟨c,g⟩) m
    · exact Or.inl ⟨Or.inl ⟨c,m⟩,u⟩
    · exact Or.inr (Or.inl ⟨Or.inl ⟨c,by simp [Ne.symm n]⟩,g⟩)
    · exact Or.inr (Or.inr ⟨Or.inl ⟨c,by simp⟩,g⟩)
  rintro l (⟨c,u⟩ | ⟨c,g⟩ | ⟨c,g⟩) m
  · exact Or.inl ⟨Or.inr ⟨c,m⟩,u⟩
  · exact Or.inr (Or.inl ⟨Or.inr ⟨c,by simp⟩,g⟩)
  · exact Or.inr (Or.inr ⟨Or.inr ⟨c,by simp [Ne.symm n]⟩,g⟩)

private noncomputable def copies (z : Nat) (C D : Clause) : Nat :=
  if C (z,false) ∨ D (z,false) then 2 else 1

private theorem inline_res (a : Both G x y z C) (d : Both G x y z D) (q : D (i,false)) :
    ∃ J t, Derive G J t 0 ∧ Both J x y z (resolve C D i) ∧ t ≤ copies z C D := by
  by_cases n : i = z
  · subst i
    simpa [copies,q] using pivot a d
  obtain ⟨J,t,f,s,u⟩ := single n a.1 d.1
  unfold copies
  split
  · obtain ⟨K,k,g,v,h⟩ := single n (a.2.grow f.subset) (d.2.grow f.subset)
    exact ⟨_,_,f.trans g,⟨s.grow g.subset,v⟩,by omega⟩
  next neg =>
    refine ⟨_,_,f,⟨s,s.mono ?_⟩,u⟩
    rintro l (h | h | ⟨(⟨c,_⟩ | ⟨c,_⟩),_⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact False.elim (neg (Or.inl c))
    · exact False.elim (neg (Or.inr c))

private def Guard (G : CNF) (z : Nat) (b : Bool) (A C : Clause) :=
  C (z,b) ∨ Holds G (fun l => A l ∨ (C l ∧ l.1 ≠ z))

private theorem Guard.grow (h : Guard G z b A C) (s : G ⊆ H) : Guard H z b A C :=
  h.imp_right (fun v => v.grow s)

private noncomputable def work (z : Nat) (b : Bool) (C D : Clause) : Nat :=
  if C (z,b) ∨ D (z,b) then 0 else 1

private theorem guard_res (a : Guard G z b A C) (d : Guard G z b A D)
    (p : C (i,true)) (q : D (i,false)) :
    ∃ J t, Derive G J t 0 ∧ Guard J z b A (resolve C D i) ∧ t ≤ work z b C D := by
  by_cases hit : resolve C D i (z,b)
  · exact ⟨_,0,.start,Or.inl hit,Nat.zero_le _⟩
  by_cases n : i = z
  · subst i
    refine ⟨_,0,.start,Or.inr ?_,Nat.zero_le _⟩
    cases b
    · have h := a.resolve_left (fun c => hit (Or.inl ⟨c,by simp⟩))
      apply h.mono
      rintro l (m | ⟨c,j⟩)
      · exact Or.inl m
      exact Or.inr ⟨Or.inl ⟨c,by rintro rfl; exact j rfl⟩,j⟩
    have h := d.resolve_left (fun c => hit (Or.inr ⟨c,by simp⟩))
    apply h.mono
    rintro l (m | ⟨c,j⟩)
    · exact Or.inl m
    exact Or.inr ⟨Or.inr ⟨c,by rintro rfl; exact j rfl⟩,j⟩
  have nc : ¬ C (z,b) := fun c => hit (Or.inl ⟨c,by simp [Ne.symm n]⟩)
  have nd : ¬ D (z,b) := fun c => hit (Or.inr ⟨c,by simp [Ne.symm n]⟩)
  have step : ∃ J t, Derive G J t 0 ∧ Holds J (fun l => A l ∨ (resolve C D i l ∧ l.1 ≠ z)) ∧
      t ≤ 1 := by
    apply simulate_step (i := i) (a.resolve_left nc) (d.resolve_left nd)
    · rintro l (m | ⟨c,j⟩) u
      · exact Or.inl m
      exact Or.inr ⟨Or.inl ⟨c,u⟩,j⟩
    rintro l (m | ⟨c,j⟩) u
    · exact Or.inl m
    exact Or.inr ⟨Or.inr ⟨c,u⟩,j⟩
  obtain ⟨J,t,f,s,u⟩ := step
  exact ⟨J,t,f,Or.inr s,by simpa [work,nc,nd] using u⟩

private theorem total (z : Nat) (C D : Clause) :
    copies z C D + work z false C D + work z true C D ≤ 3 := by
  unfold copies work
  split <;> split <;> decide

private def InlinePass (F G : CNF) (x y : Lit) (z k : Nat) :=
  ∃ J r, Derive F J r 0 ∧ (∀ C ∈ G, Both J x y z C) ∧ r ≤ k

private def Pass (F G : CNF) (z : Nat) (b : Bool) (A : Clause) (k : Nat) :=
  ∃ J r, Derive F J r 0 ∧ (∀ C ∈ G, Guard J z b A C) ∧ r ≤ k

private theorem InlinePass.res {k} (h : InlinePass F G x y z k)
    (c : C ∈ G) (d : D ∈ G) (q : D (i,false)) :
    InlinePass F (resolve C D i :: G) x y z (k + copies z C D) := by
  obtain ⟨J,r,t,g,l⟩ := h
  obtain ⟨K,s,u,v,w⟩ := inline_res (g _ c) (g _ d) q
  refine ⟨_,_,t.trans u,?_,by omega⟩
  intro E m
  rcases List.mem_cons.mp m with rfl | m
  · exact v
  exact (g _ m).grow u.subset

private theorem Pass.res {k} (h : Pass F G z b A k)
    (c : C ∈ G) (d : D ∈ G) (p : C (i,true)) (q : D (i,false)) :
    Pass F (resolve C D i :: G) z b A (k + work z b C D) := by
  obtain ⟨J,r,t,g,l⟩ := h
  obtain ⟨K,s,u,v,w⟩ := guard_res (g _ c) (g _ d) p q
  refine ⟨_,_,t.trans u,?_,by omega⟩
  intro E m
  rcases List.mem_cons.mp m with rfl | m
  · exact v
  exact (g _ m).grow u.subset

private theorem passes (d : Derive H G r 0) (e : ∀ C ∈ H, Both F x y z C)
    (s : ∀ C ∈ H, Guard F z false (pair x y) C)
    (t : ∀ J, F ⊆ J → Holds J (pair x y) → ∀ C ∈ H, Guard J z true empty C) :
    ∃ a b c, a+b+c ≤ 3*r ∧ InlinePass F G x y z a ∧ Pass F G z false (pair x y) b ∧
      ∀ J, F ⊆ J → Holds J (pair x y) → Pass J G z true empty c := by
  generalize he : 0 = k at d
  induction d with
  | start =>
    exact ⟨0,0,0,by omega,⟨_,0,.start,e,by omega⟩,⟨_,0,.start,s,by omega⟩,
      fun J f h => ⟨_,0,.start,t J f h,by omega⟩⟩
  | ext => contradiction
  | @res K k _ C D i _ c m p q ih =>
    obtain ⟨a,b,j,l,u,v,w⟩ := ih he
    exact ⟨_,_,_,by have := total z C D; omega,u.res c m q,v.res c m p q,
      fun J f h => (w J f h).res c m p q⟩

private theorem init_inline (fr : ¬ Uses F z) (u : z ≠ x.1) (v : z ≠ y.1) (w : Lit)
    (hw : pair x y w) (C : Clause) (m : C ∈ gates x y z ++ F) :
    Holds F (inlineGate x y w z C) := by
  rcases List.mem_append.mp m with g | f
  · have pos (l : Lit) (p : pair x y l) (a : z ≠ l.1) :
        Holds F (inlineGate x y w z (posGate l z)) := by
      exact Or.inl (Taut.of_pair (i := l) (Or.inr (Or.inl ⟨by simp [posGate,clause],p⟩))
        (Or.inl ⟨by simp [posGate,clause],Ne.symm a⟩))
    simp [gates] at g
    rcases g with rfl | rfl | rfl
    · refine Or.inl (Taut.of_pair (i := w) (Or.inl ?_)
        (Or.inr (Or.inr ⟨by simp [clause],rfl⟩)))
      rcases hw with rfl | rfl
      · exact ⟨by simp [clause],Ne.symm u⟩
      exact ⟨by simp [clause],Ne.symm v⟩
    · exact pos x (Or.inl rfl) u
    exact pos y (Or.inr rfl) v
  exact Or.inr ⟨C,f,fun l p => Or.inl ⟨p,fun eq => fr ⟨C,f,l.2,by rw [← eq]; exact p⟩⟩⟩

private theorem init_guard (fr : ¬ Uses F z) (u : z ≠ x.1) (v : z ≠ y.1) (sub : F ⊆ J)
    (mode : (b = false ∧ A = pair x y) ∨ (b = true ∧ Holds J (pair x y)))
    (C : Clause) (m : C ∈ gates x y z ++ F) : Guard J z b A C := by
  rcases List.mem_append.mp m with g | f
  · simp [gates] at g
    rcases mode with ⟨rfl,rfl⟩ | ⟨rfl,h⟩
    · have pos (l : Lit) (p : pair x y l) (a : z ≠ l.1) :
          Guard J z false (pair x y) (posGate l z) :=
        Or.inr (Or.inl (Taut.of_pair (A := fun j => pair x y j ∨ posGate l z j ∧ j.1 ≠ z) (i := l) (Or.inl p)
          (Or.inr ⟨by simp [posGate,clause],Ne.symm a⟩)))
      rcases g with rfl | rfl | rfl
      · exact Or.inl (by simp [clause])
      · exact pos x (Or.inl rfl) u
      exact pos y (Or.inr rfl) v
    rcases g with rfl | rfl | rfl
    · refine Or.inr (h.mono ?_)
      rintro l (rfl | rfl)
      · exact Or.inr ⟨by simp [clause],Ne.symm u⟩
      exact Or.inr ⟨by simp [clause],Ne.symm v⟩
    · exact Or.inl (by simp [clause])
    exact Or.inl (by simp [clause])
  exact Or.inr (Or.inr ⟨C,sub f,fun l p =>
    Or.inr ⟨p,fun eq => fr ⟨C,f,l.2,by rw [← eq]; exact p⟩⟩⟩)

private theorem end_pass {k} (h : Pass F G z b A k) (p : empty ∈ G) :
    ∃ J t, Derive F J t 0 ∧ Holds J A ∧ t ≤ k := by
  obtain ⟨J,t,d,g,l⟩ := h
  have v := (g _ p).resolve_left (fun h => h)
  exact ⟨J,t,d,v.mono (by rintro _ (q | ⟨q,_⟩); exact q; exact False.elim q),l⟩

private theorem finish (d : Derive F J r 0) (h : Holds J empty) :
    Resolution.Refutes F r := by
  rcases h with ⟨_,n,_⟩ | ⟨C,c,s⟩
  · exact False.elim n
  exact ⟨J,r,C,d,c,s,Nat.le_refl _⟩

/-- Eliminate a single signed gate at a factor of at most 3/2. -/
theorem one (fr : ¬ Uses F z) (u : z ≠ x.1) (v : z ≠ y.1)
    (d : Derive (gates x y z ++ F) G r 0) (p : empty ∈ G) :
    Resolution.Refutes F (3*r/2) := by
  obtain ⟨a,b,c,l,h,s,t⟩ := passes d (F := F) (z := z) (x := x) (y := y)
    (fun C m => ⟨init_inline fr u v _ (Or.inl rfl) C m,init_inline fr u v _ (Or.inr rfl) C m⟩)
    (init_guard fr u v (List.Subset.refl _) (Or.inl ⟨rfl,rfl⟩))
    (fun J sub h => init_guard fr u v sub (Or.inr ⟨rfl,h⟩))
  by_cases le : a ≤ 3*r/2
  · obtain ⟨J,j,f,g,q⟩ := h
    have e : inlineGate x y x z empty = empty := by funext l; simp [inlineGate,empty]
    exact (finish f (e ▸ (g _ p).1)).mono (by omega)
  obtain ⟨J,j,f,g,q⟩ := end_pass s p
  obtain ⟨K,k,f',g',q'⟩ := end_pass (t J f.subset g) p
  exact (finish (f.trans f') g').mono (by omega)

/-- The factor 3/2 is charged per introduction, even when resolutions
and introductions are interleaved. The output contains no introductions. -/
theorem all {e} (d : Derive F G r e) (p : empty ∈ G) :
    ∃ k, Resolution.Refutes F k ∧ 2^e * k ≤ 3^e * r := by
  induction e generalizing G r with
  | zero =>
    exact ⟨r,Resolution.refutes_iff.mpr ⟨_,_,d,p,Nat.le_refl _⟩,by simp⟩
  | succ e ih =>
    obtain ⟨J,a,b,x,y,z,f,fr,u,v,g,rfl⟩ := last_gate d
    obtain ⟨K,k,t,h,l⟩ := Resolution.refutes_iff.mp (one fr u v g p)
    obtain ⟨s,w,q⟩ := ih (f.trans t) h
    refine ⟨s,w,?_⟩
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_right_comm (2^e),Nat.mul_right_comm (3^e)]
    apply Nat.le_trans (Nat.mul_le_mul_right 2 q)
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

end Beavers.Eliminate
