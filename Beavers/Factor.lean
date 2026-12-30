import Beavers.Restriction
import Beavers.Literals

/-! Factoring a disjunction A out of one or more clauses replaces
each occurrence with a fresh variable z and adds ¬z ∨ A. We keep
only this implication in the new input. A gate in the proof supplies
the other direction when simulating the new input from the old. -/
namespace Beavers
open Classical

theorem Eligible.perm {F G n m} (e : Eligible n m F) (p : F.Perm G) : Eligible n m G := by
  have act (i) : Uses F i ↔ Uses G i := by simp only [Uses,p.mem_iff]
  refine ⟨⟨fun i a => e.bound _ ((act _).mpr a),?_,p.nodup_iff.mp e.distinct,?_⟩,
    fun i a => (act _).mp (e.active i a),p.length_eq.symm.trans e.size⟩
  · exact fun v a => e.unsat v fun C c => a C (p.mem_iff.mp c)
  intro C c
  obtain ⟨v,a⟩ := e.essential C (p.mem_iff.mpr c)
  exact ⟨v,fun D d => a D (p.mem_iff.mpr d)⟩

/-- Replay an ER refutation in a larger set of lines with the same variables. -/
theorem Refutes.replay {F G k} (p : Refutes F k) (s : F ⊆ G)
    (names : ∀ i, Uses G i → Uses F i) : Refutes G k := by
  have sim : Restriction.Sim F G (fun _ => none) :=
    ⟨names,fun C c _ => ⟨C,s c,fun _ h => ⟨h,rfl⟩⟩⟩
  obtain ⟨_,_,_,_,h,a⟩ := Restriction.restrict p sim
  exact h.mono (by omega)

theorem Refutes.perm {F G k} (p : Refutes F k) (h : F.Perm G) : Refutes G k := by
  apply p.replay h.subset
  simp only [Uses,h.mem_iff]
  exact fun _ a => a

namespace Factor

variable {F T : CNF} {n m : Nat} {C A : Clause}

def pull (n : Nat) (A C : Clause) : Clause :=
  fun l => (C l ∧ l.1 ≠ n) ∨ (C (n,true) ∧ A l)

theorem pull_same (absent : ∀ b, ¬ C (n,b)) (A) : pull n A C = C := by
  funext l
  obtain ⟨i,b⟩ := l
  by_cases eq : i = n <;> simp [pull,eq,absent]

theorem pull_tail (absent : ¬ Uses F n) (A) : F.map (pull n A) = F := by
  exact (List.map_congr_left (g := id) (fun C c => pull_same
    (fun b t => absent ⟨C,c,b,t⟩) A)).trans (List.map_id _)

private theorem separate {f : Clause → Clause} (nd : (T.map f).Nodup)
    {C D} (c : C ∈ T) (d : D ∈ T) (eq : f C = f D) : C = D := by
  induction T with
  | nil => contradiction
  | cons E T ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp c with rfl | a <;> rcases List.mem_cons.mp d with rfl | b
    · rfl
    · exact False.elim (miss (eq.symm ▸ List.mem_map_of_mem b))
    · exact False.elim (miss (eq ▸ List.mem_map_of_mem a))
    exact ih nd a b

private theorem restore {v : Assignment} {b : Bool}
    (on : Sat v A → b = true) (h : Sat v (pull n A C)) : Sat (setVar v n b) C := by
  obtain ⟨l,⟨p,h⟩ | ⟨p,h⟩,t⟩ := h
  · exact ⟨l,p,by simpa [setVar,h] using t⟩
  exact ⟨(n,true),p,by simp [setVar,on ⟨l,h,t⟩]⟩

/-- If the expanded input is minimally unsatisfiable and only positive
occurrences of z were factored, then the new input is minimally unsatisfiable. -/
theorem eligible (e : Eligible n m (T.map (pull n A)))
    (pos : ∃ C ∈ T, C (n,true)) (neg : ∀ C ∈ T, ¬ C (n,false)) :
    Eligible (n+1) (m+1) (add (n,false) A :: T) := by
  let K := add (n,false) A
  obtain ⟨P,p,h⟩ := pos
  have old {D} (d : D ∈ T) : pull n A D ∈ T.map (pull n A) := List.mem_map_of_mem d
  have bound {l} (a : A l) : l.1 < n :=
    e.bound _ ⟨_,old p,l.2,Or.inr ⟨h,a⟩⟩
  have absent (b) : ¬ A (n,b) := fun t => Nat.lt_irrefl _ (bound t)
  have miss : K ∉ T := fun a => neg K a (Or.inl rfl)
  have size := e.size
  rw [List.length_map] at size
  refine ⟨⟨?_,?_,List.nodup_cons.mpr ⟨miss,List.Pairwise.imp
    (fun ne eq => ne (congrArg (pull n A) eq)) (List.pairwise_map.mp e.distinct)⟩,?_⟩,
    ?_,by simp [size]⟩
  · rintro i ⟨C,c,b,a⟩
    by_cases ne : i = n
    · omega
    rcases List.mem_cons.mp c with rfl | d
    · exact Nat.lt_succ_of_lt (bound (a.resolve_left fun eq => ne (Prod.mk.inj eq).1))
    exact Nat.lt_succ_of_lt (e.bound i ⟨_,old d,b,Or.inl ⟨a,ne⟩⟩)
  · intro v model
    apply e.unsat v
    intro D d
    obtain ⟨C,c,rfl⟩ := List.mem_map.mp d
    obtain ⟨⟨i,b⟩,a,q⟩ := model _ (List.mem_cons_of_mem _ c)
    by_cases ne : i = n
    · subst i
      cases b
      · exact False.elim (neg _ c a)
      obtain ⟨l,u,t⟩ := model _ List.mem_cons_self
      exact ⟨l,Or.inr ⟨a,u.resolve_left (by rintro rfl; simp at q t; exact Bool.noConfusion (q.symm.trans t))⟩,t⟩
    exact ⟨_,Or.inl ⟨a,ne⟩,q⟩
  · intro C c
    rcases List.mem_cons.mp c with rfl | c
    · obtain ⟨v,a⟩ := e.essential _ (old p)
      refine ⟨setVar v n true,?_⟩
      intro D d ne
      have u := (List.mem_cons.mp d).resolve_left ne
      by_cases eq : D = P
      · exact ⟨(n,true),eq.symm ▸ h,by simp [setVar]⟩
      exact restore (fun _ => rfl) (a _ (old u) (fun t => eq (separate e.distinct u p t)))
    obtain ⟨v,a⟩ := e.essential _ (old c)
    let b := decide (Sat v A)
    refine ⟨setVar v n b,?_⟩
    intro D d ne
    rcases List.mem_cons.mp d with rfl | d
    · by_cases s : Sat v A
      · obtain ⟨l,x,y⟩ := sat_set (b := b) s absent
        exact ⟨l,Or.inr x,y⟩
      exact ⟨(n,false),Or.inl rfl,by simp [setVar,b,s]⟩
    exact restore (fun t => decide_eq_true t) (a _ (old d)
      (fun t => ne (separate e.distinct d c t)))
  intro i lt
  by_cases eq : i = n
  · subst i; exact ⟨K,List.mem_cons_self,false,Or.inl rfl⟩
  obtain ⟨D,d,b,t⟩ := e.active i (by omega)
  obtain ⟨C,c,rfl⟩ := List.mem_map.mp d
  rcases t with ⟨w,_⟩ | ⟨_,w⟩
  · exact ⟨C,List.mem_cons_of_mem _ c,b,w⟩
  exact ⟨K,List.mem_cons_self,b,Or.inr w⟩

theorem swap (x y C) : add x (add y C) = add y (add x C) := by
  funext l; simp only [add]; grind

theorem dup (x C) : add x (add x C) = add x C := by
  funext l; simp only [add]; grind

theorem one (x) : add x empty = clause [x] := by funext l; simp [add,empty,clause]
theorem cons (l L) : add l (clause L) = clause (l :: L) := by funext j; simp [add,clause]

/-- Replace a single signed literal by the positive output using its gate clause. -/
theorem replace {G r e} {x : Lit} (d : Derive F G r e)
    (c : add x C ∈ G) (a : clause [(n,true),negate x] ∈ G)
    (ne : x.1 ≠ n) (no : ¬ C x) :
    Derive F (add (n,true) C :: G) (r+1) e := by
  obtain ⟨i,b⟩ := x
  change i ≠ n at ne
  cases b
  · have eq : resolve (clause [(n,true),negate (i,false)]) (add (i,false) C) i =
        add (n,true) C := by
      funext l
      simp only [resolve,add,clause,negate,List.mem_cons,List.mem_nil_iff,or_false]
      grind
    rw [← eq]
    exact d.res a c (by simp [clause,negate]) (Or.inl rfl)
  · have eq : resolve (add (i,true) C) (clause [(n,true),negate (i,true)]) i =
        add (n,true) C := by
      funext l
      simp only [resolve,add,clause,negate,List.mem_cons,List.mem_nil_iff,or_false]
      grind
    rw [← eq]
    exact d.res c a (Or.inl rfl) (by simp [clause,negate])

private theorem bound_after {G r} (d : Derive F G r 0) (b : Bounded F n) : Bounded G n := by
  generalize eq : 0 = e at d
  induction d with
  | start => exact b
  | res _ c a _ _ ih =>
    rintro j ⟨D,s,t,p⟩
    rcases List.mem_cons.mp s with rfl | m
    · rcases p with ⟨p,_⟩ | ⟨p,_⟩
      · exact ih eq _ ⟨_,c,t,p⟩
      exact ih eq _ ⟨_,a,t,p⟩
    exact ih eq _ ⟨_,m,t,p⟩
  | ext => contradiction

/-- Two resolutions after one introduction suffice for both local changes. -/
theorem transfer {G H : CNF} {x y : Lit} {k} (b : Bounded F n)
    (e : Eligible (n+1) m H) (a : x.1 < n) (c : y.1 < n)
    (d : Derive (gates x y n ++ F) G 2 0) (sub : H ⊆ G) (p : Refutes H k) :
    Refutes F (k+3) := by
  have bound : Bounded (gates x y n ++ F) (n+1) := by
    rintro i ⟨D,h,t,q⟩
    rcases List.mem_append.mp h with u | u
    · simp [gates] at u
      rcases u with rfl | rfl | rfl <;> simp [clause,negate] at q <;> grind
    exact Nat.lt_succ_of_lt (b i ⟨_,u,t,q⟩)
  have introStep : Derive F (gates x y n ++ F) 0 1 :=
    Derive.start.ext _ _ _ (fun h => Nat.lt_irrefl _ (b n h))
      (Ne.symm (Nat.ne_of_lt a)) (Ne.symm (Nat.ne_of_lt c))
  obtain ⟨J,r,t,g,z,l⟩ := p.replay sub (fun i h => e.active _ (bound_after d bound i h))
  exact ⟨_,_,_,(introStep.trans d).trans g,z,by omega⟩

end Factor
end Beavers
