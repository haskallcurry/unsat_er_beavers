import Beavers.Prefix

/-! Signed permutations preserve the length of ordinary resolution proofs.
This lets a prefix search check one representative per orbit of first moves.
No permutation of signs is applied to an ER introduction. -/
namespace Beavers.Certificate.Prefix

structure Perm where
  n : Nat
  codes : List Nat

namespace Perm

def ix (p : Perm) (i : Nat) := if i < p.n then p.codes[i]?.getD 0 / 2 else i
def neg (p : Perm) (i : Nat) := (p.codes[i]?.getD 0).testBit 0

def lit (p : Perm) (l : Lit) : Lit := (p.ix l.1,l.2 != p.neg l.1)
def pull (p : Perm) (C : Clause) : Clause := fun x => C (p.lit x)

def Valid (p : Perm) :=
  (∀ i ∈ List.range p.n, p.ix i < p.n ∧ ∀ j ∈ List.range p.n, p.ix i = p.ix j → i = j) ∧
  (∀ i ∈ List.range p.n, ∃ j ∈ List.range p.n, p.ix j = i)

def Sends (p : Perm) (A B : List Nat) :=
  ∀ c ∈ A, ∃ d ∈ B, ∀ i ∈ List.range p.n, ∀ b : Bool,
    c.testBit (index (p.lit (i,b))) = d.testBit (index (i,b))

instance (p : Perm) : Decidable p.Valid := by unfold Valid; infer_instance
instance (p : Perm) (A B) : Decidable (p.Sends A B) := by unfold Sends; infer_instance

variable {p : Perm} (h : p.Valid)
include h

theorem lit_inj : Function.Injective p.lit := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  have eq : p.ix i = p.ix j := congrArg Prod.fst e
  have same : i = j := by
    by_cases u : i < p.n
    · have t := h.1 i (List.mem_range.mpr u)
      by_cases v : j < p.n
      · exact t.2 j (List.mem_range.mpr v) eq
      rw [eq,ix,ite_eq_right v] at t
      omega
    by_cases v : j < p.n
    · have t := (h.1 j (List.mem_range.mpr v)).1
      rw [← eq,ix,ite_eq_right u] at t
      omega
    simpa [ix,u,v] using eq
  subst j
  cases a <;> cases b <;> cases t : p.neg i <;> simp [lit,t] at e ⊢

theorem mapProof {F G r} (d : Derive F G r 0) :
    Derive (F.map p.pull) (G.map p.pull) r 0 := by
  generalize he : 0 = e at d
  induction d with
  | start => exact .start
  | ext => contradiction
  | @res H r _ C D i _ c d a b ih =>
    obtain ⟨j,t⟩ : ∃ j, p.ix j = i := by
      by_cases x : i < p.n
      · obtain ⟨j,_,q⟩ := h.2 i (List.mem_range.mpr x)
        exact ⟨j,q⟩
      exact ⟨i,by simp [ix,x]⟩
    rw [List.map_cons]
    have u := List.mem_map_of_mem (f := p.pull) c
    have v := List.mem_map_of_mem (f := p.pull) d
    cases s : p.neg j
    · have l : p.lit (j,true) = (i,true) := by simp [lit,t,s]
      have m : p.lit (j,false) = (i,false) := by simp [lit,t,s]
      have eq : p.pull (resolve C D i) = resolve (p.pull C) (p.pull D) j := by
        funext x
        simp only [pull,resolve,← l,← m,Ne,(lit_inj h).eq_iff]
      rw [eq]
      exact (ih he).res u v (by unfold pull; rwa [l]) (by unfold pull; rwa [m])
    · have l : p.lit (j,true) = (i,false) := by simp [lit,t,s]
      have m : p.lit (j,false) = (i,true) := by simp [lit,t,s]
      have eq : p.pull (resolve C D i) = resolve (p.pull D) (p.pull C) j := by
        funext x
        simp only [pull,resolve,← l,← m,Ne,(lit_inj h).eq_iff,or_comm]
      rw [eq]
      exact (ih he).res v u (by unfold pull; rwa [l]) (by unfold pull; rwa [m])

theorem transfer {A B k} (f : p.Sends A B) (a : Cheap (A.map (decode p.n)) k) :
    Cheap (B.map (decode p.n)) k := by
  have sub : (A.map (decode p.n)).map p.pull ⊆ B.map (decode p.n) := by
    intro X m
    obtain ⟨C,c,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,q,rfl⟩ := List.mem_map.mp c
    obtain ⟨d,l,z⟩ := f v q
    refine List.mem_map.mpr ⟨d,l,?_⟩
    funext ⟨i,b⟩
    by_cases t : i < p.n
    · have j := List.mem_range.mpr t
      exact propext (by simp only [decode,pull,lit,t,(h.1 i j).1,true_and]; exact
        (z i j b).symm ▸ Iff.rfl)
    simp [decode,pull,lit,ix,t]
  obtain ⟨G,r,d,m,b⟩ := a
  obtain ⟨J,g,u⟩ := (mapProof h d).weaken sub
  have eq : p.pull empty = empty := rfl
  exact ⟨J,r,g,eq ▸ u (List.mem_map_of_mem m),b⟩

end Perm

def Produces (N : Nat) (L : List Nat) (x : Nat) :=
  (∃ c ∈ L, ∃ d ∈ L, ∃ i ∈ List.range N, c.testBit (2*i+1) ∧ d.testBit (2*i) ∧ x = combine c d i) ∧
  ∀ i ∈ List.range N, x.testBit (2*i+1) → x.testBit (2*i) = false

instance (N L x) : Decidable (Produces N L x) := by unfold Produces; infer_instance

variable {N k : Nat} {L : List Nat}

theorem Produces.legal {x} (a : Produces N L x) : Legal N L x := by
  obtain ⟨⟨c,u,d,v,i,m,p,q,rfl⟩,clean⟩ := a
  have t := List.mem_range.mp m
  have b : decode N c (i,true) := ⟨t,p⟩
  have e : decode N d (i,false) := ⟨t,q⟩
  refine ⟨c,u,d,v,i,b,e,?_,rfl⟩
  rw [← combine_eq b e]
  rintro ⟨j,r,s⟩
  exact Bool.noConfusion (s.2.symm.trans (clean _ (List.mem_range.mpr r.1) r.2))

/-- After ruling out the representative x, discard every move that
maps to x by a signed permutation preserving the input. All earlier
orbits stay excluded, even when choosing x was only hypothetical. -/
theorem advance {x before tail after} {perms : List (List Nat)}
    (bounded : ∀ c ∈ L, c < 2^(2*N)) (good : Good N L)
    (ready : Ready N L before (k+1))
    (sub : ∀ y ∈ before, y ∈ x :: tail)
    (rep : ∀ y ∈ before, y ∈ after ∨ ∃ codes ∈ perms,
       let p := Perm.mk N codes
       p.Valid ∧ p.Sends (y :: L) (x :: L))
    (move : Produces N L x)
    (no : Good N (x :: L) → Ready N (x :: L) (newMoves N x L tail) k →
      ¬ Cheap ((x :: L).map (decode N)) (k+1)) :
    Ready N L after (k+1) := by
  intro y act
  rcases rep y (ready y act) with m | ⟨codes,_,a,b⟩
  · exact m
  obtain ⟨_,clean,der⟩ := legal_info move.legal bounded
  have g : Good N (x :: L) := by
    intro c m
    rcases List.mem_cons.mp m with rfl | m
    · exact clean
    · exact good c m
  have r := next_ready (moves := tail) (k := k) der g (fun z hz => sub z (ready z hz))
  exact False.elim (no g r (Perm.transfer a b act.2.2))

end Beavers.Certificate.Prefix
