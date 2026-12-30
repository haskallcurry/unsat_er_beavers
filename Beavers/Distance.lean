import Beavers.Upper

/-! Lower bounds from a sequence of assignments. Charge each
resolution to the first assignment falsifying its conclusion.
If all clauses missed by v share d literals distinguishing v from
an earlier w, the first d-1 charges needed at v cannot go to w.
Every assignment can be extended to satisfy the gate clauses. -/
namespace Beavers.Distance

/-- Coordinates retained in all available clauses falsified by v. -/
structure Common (F : CNF) (v : Assignment) (L : List Nat) : Prop where
  nd : L.Nodup
  active : ∀ i ∈ L, Uses F i
  all : ∀ C ∈ F, ¬ Sat v C → ∀ i ∈ L, C (i,!(v i))

/-- The first assignment needs k common coordinates. A later one
also needs k+1 separating it from each earlier assignment. The
sets of separating coordinates may be different for different pairs. -/
def Cost (F : CNF) (v : Assignment) (earlier : List Assignment) (k : Nat) :=
  k = 0 ∨ (∃ L, Common F v L ∧ k ≤ L.length) ∧
    ∀ w ∈ earlier, ∃ L, Common F v L ∧ k < L.length ∧ ∀ i ∈ L, v i ≠ w i

/-- New assignments go at the head of the list. -/
inductive Count (F : CNF) : List Assignment → Nat → Prop where
  | nil : Count F [] 0
  | cons {V k v j} : Count F V k → Cost F v V j → Count F (v :: V) (k+j)

variable {F : CNF} {v : Assignment} {V : List Assignment} {L : List Nat}
  {k z : Nat} {x y : Lit} {C D R : Clause}

private def extend (x y : Lit) (z : Nat) (v : Assignment) := setVar v z (litVal v x || litVal v y)

theorem Common.unchanged (h : Common F v L) (f : ¬ Uses F z)
    {i} (m : i ∈ L) (w : Assignment) : extend x y z w i = w i := by
  have ne : i ≠ z := fun e => f (e ▸ h.active i m)
  simp [extend,setVar,ne]

theorem Common.gate (h : Common F v L) (f : ¬ Uses F z) (u : z ≠ x.1) (t : z ≠ y.1) :
    Common (gates x y z ++ F) (extend x y z v) L := by
  refine ⟨h.nd,?_,?_⟩
  · intro i m
    obtain ⟨E,e,p⟩ := h.active i m
    exact ⟨E,List.mem_append_right _ e,p⟩
  intro E m n i a
  rcases List.mem_append.mp m with j | j
  · exact False.elim (n (sat_gates v u t E j))
  rw [h.unchanged f a]
  exact h.all E j (fun sat => n (sat_set sat (fun d e => f ⟨_,j,d,e⟩))) i a

private theorem Count.gate (h : Count F V k) (f : ¬ Uses F z) (u : z ≠ x.1) (t : z ≠ y.1) :
    Count (gates x y z ++ F) (V.map (extend x y z)) k := by
  induction h with
  | nil => exact .nil
  | cons _ p ih =>
    apply Count.cons ih
    rcases p with e | ⟨⟨L,h,a⟩,s⟩
    · exact Or.inl e
    refine Or.inr ⟨⟨L,h.gate f u t,a⟩,?_⟩
    intro w m
    obtain ⟨b,r,rfl⟩ := List.mem_map.mp m
    obtain ⟨M,j,l,d⟩ := s b r
    refine ⟨M,j.gate f u t,l,?_⟩
    intro i q
    rw [j.unchanged f q,j.unchanged f q]
    exact d i q

theorem Common.keep (h : Common F v L) (s : Sat v R) :
    Common (R :: F) v L := by
  refine ⟨h.nd,?_,?_⟩
  · intro i m
    obtain ⟨E,e,p⟩ := h.active i m
    exact ⟨E,List.mem_cons_of_mem _ e,p⟩
  intro E e n
  exact h.all E ((List.mem_cons.mp e).resolve_left (by rintro rfl; contradiction)) n

private theorem Cost.keep (h : Cost F v V k) (s : Sat v R) : Cost (R :: F) v V k := by
  rcases h with e | ⟨⟨L,t,a⟩,p⟩
  · exact Or.inl e
  refine Or.inr ⟨⟨L,t.keep s,a⟩,?_⟩
  intro w m
  obtain ⟨M,j,l,d⟩ := p w m
  exact ⟨M,j.keep s,l,d⟩

private theorem Count.keep (h : Count F V k) (s : ∀ v ∈ V, Sat v R) :
    Count (R :: F) V k := by
  induction h with
  | nil => exact .nil
  | cons _ t ih =>
    exact .cons (ih (fun _ m => s _ (List.mem_cons_of_mem _ m))) (t.keep (s _ List.mem_cons_self))

theorem Common.lose (h : Common F v L) (c : C ∈ F) (d : D ∈ F) (i : Nat) :
    Common (resolve C D i :: F) v (L.erase i) := by
  refine ⟨h.nd.erase i,?_,?_⟩
  · intro j m
    obtain ⟨E,e,p⟩ := h.active j (List.mem_of_mem_erase m)
    exact ⟨E,List.mem_cons_of_mem _ e,p⟩
  intro E e n j m
  have a := List.mem_of_mem_erase m
  rcases List.mem_cons.mp e with rfl | e
  · have ne : j ≠ i := by rintro rfl; exact h.nd.not_mem_erase m
    by_cases t : Sat v C
    · have b : ¬ Sat v D := fun h => n (sat_resolve i t h)
      exact Or.inr ⟨h.all D d b j a,by simp [ne]⟩
    exact Or.inl ⟨h.all C c t j a,by simp [ne]⟩
  exact h.all E e n j a

private theorem Cost.lose (h : Cost F v V k) (c : C ∈ F) (d : D ∈ F) (i : Nat)
    (n : ¬ Sat v (resolve C D i)) (pos : 0 < k) :
    Cost (resolve C D i :: F) v V (k-1) ∧ ∀ w ∈ V, Sat w (resolve C D i) := by
  rcases h with e | ⟨⟨L,t,a⟩,p⟩
  · omega
  have len (M : List Nat) : M.length ≤ (M.erase i).length + 1 := by
    rw [List.length_erase]; split <;> omega
  constructor
  · refine Or.inr ⟨⟨_,t.lose c d i,by have := len L; omega⟩,?_⟩
    intro w m
    obtain ⟨M,j,l,u⟩ := p w m
    exact ⟨_,j.lose c d i,by have := len M; omega,fun _ r => u _ (List.mem_of_mem_erase r)⟩
  intro w m
  obtain ⟨M,j,l,u⟩ := p w m
  obtain ⟨a,b⟩ := List.exists_mem_of_length_pos (show 0 < (M.erase i).length by have := len M; omega)
  have := u _ (List.mem_of_mem_erase b)
  refine ⟨_,(j.lose c d i).all _ List.mem_cons_self n a b,?_⟩
  change w a = !(v a)
  cases q : v a <;> cases r : w a <;> simp_all

private theorem Count.step (h : Count F V k) (c : C ∈ F) (d : D ∈ F) (i : Nat) :
    ∃ t, Count (resolve C D i :: F) V t ∧ k ≤ t+1 := by
  induction h with
  | nil => exact ⟨_,.nil,by decide⟩
  | @cons V k v j h a ih =>
    obtain ⟨t,g,b⟩ := ih
    by_cases zero : j = 0
    · exact ⟨_,.cons g (Or.inl zero),by omega⟩
    by_cases s : Sat v (resolve C D i)
    · exact ⟨_,.cons g (a.keep s),by omega⟩
    obtain ⟨w,r⟩ := a.lose c d i s (by omega)
    exact ⟨_,.cons (h.keep r) w,by omega⟩

private theorem Count.done (h : Count F V k) (e : empty ∈ F) : k = 0 := by
  induction h with
  | nil => rfl
  | cons _ a ih =>
    rcases a with z | ⟨⟨L,t,b⟩,_⟩
    · omega
    by_cases pos : 0 < L.length
    · obtain ⟨i,m⟩ := List.exists_mem_of_length_pos pos
      exact False.elim (t.all _ e (by simp [Sat,empty]) i m)
    omega

theorem Count.lower (h : Count F V k) {j} (p : Refutes F j) : k ≤ j := by
  have aux {G r e} (d : Derive F G r e) : ∃ U t, Count G U t ∧ k ≤ t+r := by
    induction d with
    | start => exact ⟨V,k,h,by omega⟩
    | ext _ _ _ _ f u t ih =>
      obtain ⟨U,l,w,b⟩ := ih
      exact ⟨_,l,w.gate f u t,b⟩
    | res _ c d _ _ ih =>
      obtain ⟨U,l,w,b⟩ := ih
      obtain ⟨t,q,r⟩ := w.step c d _
      exact ⟨_,_,q,by omega⟩
  obtain ⟨_,_,_,d,a,r⟩ := p
  obtain ⟨_,_,w,b⟩ := aux d
  have := w.done a
  omega

end Beavers.Distance
