import Beavers.Square
import Beavers.Sparse

/-! Transport ordinary resolution proofs from a subproblem back to the
original formula. A contains falsified literals, L lists free variables,
and F contains the input clauses still in use. -/
namespace Beavers.Small
open Classical

structure Problem (F : CNF) (A : Clause) (L : List Nat) : Prop extends State F A where
  nd : L.Nodup
  free : ∀ i ∈ L, ∀ b, ¬ A (i,b)
  scope : ∀ C ∈ F, ∀ l, C l → A l ∨ l.1 ∈ L

theorem Problem.start {F n} (u : Unsat F) (b : Bounded F n) :
    Problem F empty (List.range n) where
  toState := initial u
  nd := List.nodup_range
  free := by simp [empty]
  scope := fun C c l p => Or.inr (List.mem_range.mpr (b l.1 ⟨C,c,l.2,p⟩))

theorem Problem.step {F A L i} (h : Problem F A L) (m : i ∈ L) (b : Bool) :
    Problem (dropLit F (i,b)) (add (i,!b) A) (L.erase i) where
  toState := h.toState.branch ⟨h.free _ m _,h.free _ m _⟩
  nd := h.nd.erase i
  free := by
    intro j a t
    have ne : j ≠ i := by rintro rfl; exact h.nd.not_mem_erase a
    simp [add,ne,h.free _ (List.mem_of_mem_erase a)]
  scope := by
    rintro C c ⟨j,a⟩ p
    obtain ⟨d,q⟩ := in_drop.mp c
    rcases h.scope C d _ p with t | t
    · exact Or.inl (Or.inr t)
    · by_cases eq : j = i
      · subst j
        have ne : a ≠ b := by rintro rfl; contradiction
        exact Or.inl (Or.inl (by cases a <;> cases b <;> simp_all))
      · exact Or.inr ((List.mem_erase_of_ne eq).mpr t)

def renum (L : List Nat) (C : Clause) : Clause :=
  fun l => ∃ j ∈ L, L.idxOf j = l.1 ∧ C (j,l.2)

private theorem unique {L : List Nat} {i j} (a : i ∈ L) (b : j ∈ L)
    (e : L.idxOf i = L.idxOf j) : i = j := by
  have x := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr a)
  have y := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr b)
  simp only [e] at x
  exact x.symm.trans y

theorem Problem.renumber {F A L} (h : Problem F A L) :
    Bounded (F.map (renum L)) L.length ∧ Unsat (F.map (renum L)) := by
  constructor
  · rintro i ⟨C,c,b,p⟩
    obtain ⟨D,d,rfl⟩ := List.mem_map.mp c
    obtain ⟨j,m,e,_⟩ := p
    change L.idxOf j = i at e
    exact e ▸ List.idxOf_lt_length_iff.mpr m
  · intro v sat
    obtain ⟨w,q⟩ := h.valid
    let x := fun i => if i ∈ L then v (L.idxOf i) else w i
    apply h.cover x
    · rintro ⟨⟨i,b⟩,p,e⟩
      have ne : i ∉ L := fun m => h.free i m b p
      exact q ⟨(i,b),p,by simpa [x,ne] using e⟩
    · intro C c
      obtain ⟨⟨i,b⟩,⟨j,m,e,p⟩,t⟩ := sat (renum L C) (List.mem_map_of_mem c)
      exact ⟨(j,b),p,by simpa [x,m,e] using t⟩

private def Lifts (G H : CNF) (A : Clause) (L : List Nat) :=
  ∀ C ∈ G, ∃ D ∈ H, ∀ l, D l → A l ∨ (l.1 ∈ L ∧ C (L.idxOf l.1,l.2))

private theorem lift_res {G H A L C D i} (s : Lifts G H A L) (c : C ∈ G) (d : D ∈ G) :
    ∃ J k, Derive H J k 0 ∧ Lifts (resolve C D i :: G) J A L ∧ k ≤ 1 := by
  obtain ⟨X,x,p⟩ := s C c
  obtain ⟨Y,y,q⟩ := s D d
  let R := resolve C D i
  have keep (h : ∃ Z ∈ H, ∀ l, Z l → A l ∨ (l.1 ∈ L ∧ R (L.idxOf l.1,l.2))) :
      Lifts (R :: G) H A L := by
    intro E e
    rcases List.mem_cons.mp e with rfl | m
    · exact h
    · exact s E m
  by_cases a : ∃ j ∈ L, L.idxOf j = i ∧ X (j,true)
  · obtain ⟨j,m,rfl,t⟩ := a
    by_cases b : Y (j,false)
    · refine ⟨_,_,Derive.start.res x y t b,?_,by decide⟩
      intro E e
      rcases List.mem_cons.mp e with rfl | e
      · refine ⟨_,List.mem_cons_self,?_⟩
        rintro ⟨r,z⟩ (⟨g,n⟩ | ⟨g,n⟩)
        · rcases p _ g with h | ⟨u,v⟩
          · exact Or.inl h
          · exact Or.inr ⟨u,Or.inl ⟨v,fun eq => n (Prod.ext (unique u m (Prod.mk.inj eq).1)
              (Prod.mk.inj eq).2)⟩⟩
        · rcases q _ g with h | ⟨u,v⟩
          · exact Or.inl h
          · exact Or.inr ⟨u,Or.inr ⟨v,fun eq => n (Prod.ext (unique u m (Prod.mk.inj eq).1)
              (Prod.mk.inj eq).2)⟩⟩
      · obtain ⟨Z,z,h⟩ := s E e
        exact ⟨Z,List.mem_cons_of_mem _ z,h⟩
    · refine ⟨H,0,.start,keep ⟨Y,y,?_⟩,by decide⟩
      rintro ⟨r,z⟩ g
      rcases q _ g with h | ⟨u,v⟩
      · exact Or.inl h
      · refine Or.inr ⟨u,Or.inr ⟨v,?_⟩⟩
        intro eq
        obtain ⟨e,f⟩ := Prod.mk.inj eq
        have rj : r = j := unique u m e
        change z = false at f
        exact b (by simpa [rj,f] using g)
  · refine ⟨H,0,.start,keep ⟨X,x,?_⟩,by decide⟩
    rintro ⟨r,z⟩ g
    rcases p _ g with h | ⟨u,v⟩
    · exact Or.inl h
    · refine Or.inr ⟨u,Or.inl ⟨v,?_⟩⟩
      intro eq
      obtain ⟨e,f⟩ := Prod.mk.inj eq
      change z = true at f
      exact a ⟨r,u,e,by simpa [f] using g⟩

theorem Problem.pull {F A L H k} (h : Problem F A L) (s : F ⊆ H)
    (p : Prove (F.map (renum L)) empty k) : Prove H A k := by
  obtain ⟨G,r,C,d,c,t,l⟩ := p
  have sim : ∃ J a, Derive H J a 0 ∧ Lifts G J A L ∧ a ≤ r := by
    clear c t l
    generalize he : 0 = e at d
    induction d with
    | start =>
      refine ⟨H,0,.start,?_,by decide⟩
      intro X x
      obtain ⟨Y,y,rfl⟩ := List.mem_map.mp x
      exact ⟨Y,s y,fun a b => (h.scope Y y a b).imp_right fun m => ⟨m,a.1,m,rfl,b⟩⟩
    | @res _ _ _ _ _ i _ x y _ _ ih =>
      obtain ⟨J,a,d',u,v⟩ := ih he
      obtain ⟨K,b,f,g,z⟩ := lift_res (i := i) u x y
      exact ⟨_,_,d'.trans f,g,by omega⟩
    | ext => contradiction
  obtain ⟨J,a,d',u,v⟩ := sim
  obtain ⟨X,x,g⟩ := u C c
  exact ⟨J,a,X,d',x,fun z b => (g z b).resolve_right (fun m => t _ m.2),by omega⟩

end Beavers.Small
