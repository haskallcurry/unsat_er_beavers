import Beavers.Upper

namespace Beavers

structure Hard (F : CNF) (n : Nat) : Prop where
  bound : Bounded F n
  unsat : Unsat F
  distinct : F.Nodup
  essential : ∀ C ∈ F, ∃ v, ∀ D ∈ F, D ≠ C → Sat v D

theorem Hard.lower {F n k} (h : Hard F n) (p : Refutes F k) : F.length - 1 ≤ k := by
  obtain ⟨_,_,_,d,a,t⟩ := p
  obtain ⟨S,s,l,u⟩ := d.core a
  have sub : F ⊆ S := by
    intro C c
    obtain ⟨v,m⟩ := h.essential C c
    exact Classical.byContradiction fun ne =>
      u v (fun D b => m D (s b) (by rintro rfl; contradiction))
  have := h.distinct.length_le_of_subset sub
  omega

theorem Bounded.absent {F n} (b : Bounded F n) {C} (c : C ∈ F) (a : Bool) :
    ¬ C (n,a) := fun h => Nat.lt_irrefl n (b n ⟨C,c,a,h⟩)

def join (n : Nat) (F G : CNF) :=
  F.map (add (n,true)) ++ G.map (add (n,false))

theorem nodup_add {F n} (h : Hard F n) (b : Bool) :
    (F.map (add (n,b))).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ h.distinct
  intro C D c d ne eq
  apply ne
  funext l
  apply propext
  by_cases a : l = (n,b)
  · subst l; simp [h.bound.absent c,h.bound.absent d]
  · have := congrFun eq l
    simpa [add,a] using this

theorem join_bound {F H n} (f : Bounded F n) (b : Bounded H n) :
    Bounded (join n F H) (n+1) := by
  rintro i ⟨C,c,a,p⟩
  rcases List.mem_append.mp c with c | c <;>
    obtain ⟨D,d,rfl⟩ := List.mem_map.mp c <;> rcases p with eq | p
  · simp at eq; omega
  · exact Nat.lt_succ_of_lt (f i ⟨D,d,a,p⟩)
  · simp at eq; omega
  · exact Nat.lt_succ_of_lt (b i ⟨D,d,a,p⟩)

theorem join_unsat {F H n} (f : Unsat F) (b : Unsat H) : Unsat (join n F H) := by
  intro v m
  cases h : v n with
  | false =>
    apply f v
    intro C c
    obtain ⟨l,p,q⟩ := m (add (n,true) C) (List.mem_append_left _ (List.mem_map_of_mem c))
    exact ⟨l,p.resolve_left (by rintro rfl; simp [h] at q),q⟩
  | true =>
    apply b v
    intro C c
    obtain ⟨l,p,q⟩ := m (add (n,false) C) (List.mem_append_right _ (List.mem_map_of_mem c))
    exact ⟨l,p.resolve_left (by rintro rfl; simp [h] at q),q⟩

private theorem private_branch {F G : CNF} {n} (h : Hard F n) (a b : Bool)
    {C} (c : C ∈ F.map (add (n,a))) :
    ∃ v, (∀ D ∈ F.map (add (n,a)), D ≠ C → Sat v D) ∧ Models v (G.map (add (n,b))) := by
  obtain ⟨E,e,rfl⟩ := List.mem_map.mp c
  obtain ⟨v,m⟩ := h.essential E e
  refine ⟨setVar v n b,?_,?_⟩
  · intro D d ne
    obtain ⟨J,j,rfl⟩ := List.mem_map.mp d
    obtain ⟨l,p,q⟩ := sat_set (b := b) (m J j (by rintro rfl; contradiction)) (h.bound.absent j)
    exact ⟨l,Or.inr p,q⟩
  · intro D d
    obtain ⟨J,_,rfl⟩ := List.mem_map.mp d
    exact ⟨(n,b),Or.inl rfl,by simp [setVar]⟩

theorem Hard.join {F G n} (f : Hard F n) (g : Hard G n) :
    Hard (Beavers.join n F G) (n+1) where
  bound := join_bound f.bound g.bound
  unsat := join_unsat f.unsat g.unsat
  distinct := by
    refine List.nodup_append.mpr ⟨nodup_add f _,nodup_add g _,?_⟩
    intro C c D d eq
    obtain ⟨E,_,rfl⟩ := List.mem_map.mp c
    obtain ⟨J,j,rfl⟩ := List.mem_map.mp d
    have := congrFun eq (n,true)
    simp [add,g.bound.absent j] at this
  essential := by
    intro C c
    rcases List.mem_append.mp c with p | p
    · obtain ⟨v,m,t⟩ := private_branch (G := G) f true false p
      exact ⟨v,fun D d ne => (List.mem_append.mp d).elim (fun a => m D a ne) (t D)⟩
    · obtain ⟨v,m,t⟩ := private_branch (G := F) g false true p
      exact ⟨v,fun D d ne => (List.mem_append.mp d).elim (t D) (fun a => m D a ne)⟩

theorem hard_one (n) : Hard [empty] n := by
  constructor <;> simp [Bounded,Uses,Unsat,Models,Sat,empty]

/-- Every feasible positive leaf count is realized by a minimal UNSAT CNF. -/
theorem hard_exists (n m : Nat) (pos : 1 ≤ m) (cap : m ≤ 2^n) :
    ∃ F, Hard F n ∧ F.length = m := by
  induction n generalizing m with
  | zero =>
    simp at cap
    exact ⟨_,hard_one 0,by simp; omega⟩
  | succ n ih =>
    by_cases small : m = 1
    · exact ⟨_,hard_one _,by simp [small]⟩
    rw [Nat.pow_succ] at cap
    obtain ⟨F,f,a⟩ := ih (m/2) (by omega) (by omega)
    obtain ⟨G,g,b⟩ := ih (m-m/2) (by omega) (by omega)
    exact ⟨_,f.join g,by simp [join,a,b]; omega⟩

end Beavers
