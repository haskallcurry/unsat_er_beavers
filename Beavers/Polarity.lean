import Beavers.Upper

namespace Beavers

/-- All clauses falsified by the constant assignment !b still contain
every literal of polarity b indexed by L. -/
def Retains (F : CNF) (b : Bool) (L : List Nat) :=
  ∀ C ∈ F, ¬ Sat (fun _ => !b) C → ∀ i ∈ L, C (i,b)

private theorem Retains.gate {F b L} (h : Retains F b L) {x y z}
    (a : z ≠ x) (t : z ≠ y) : Retains (gates x y z ++ F) b L := by
  intro C c no
  rcases List.mem_append.mp c with p | p
  · have eq : setVar (fun _ => !b) z ((!b) || (!b)) = (fun _ => !b) := by
      funext i; simp [setVar]
    have sat := sat_gates (fun _ => !b) a t C p
    rw [eq] at sat
    exact False.elim (no sat)
  · exact h C p no

private theorem Retains.keep {F b L R} (h : Retains F b L) (sat : Sat (fun _ => !b) R) :
    Retains (R :: F) b L := by
  intro C c no
  exact h C ((List.mem_cons.mp c).resolve_left (by rintro rfl; contradiction)) no

private theorem Retains.lose {F b L R C i} (h : Retains F b L) (nd : L.Nodup)
    (c : C ∈ F) (sub : ∀ l, C l → l ≠ (i,b) → R l) :
    Retains (R :: F) b (L.erase i) := by
  intro D d no j m
  rcases List.mem_cons.mp d with rfl | d
  · have bad : ¬ Sat (fun _ => !b) C := by
      rintro ⟨l,p,q⟩
      exact no ⟨l,sub l p (by rintro rfl; simp at q),q⟩
    exact sub _ (h C c bad j (List.mem_of_mem_erase m))
      (fun e => nd.not_mem_erase ((Prod.mk.inj e).1 ▸ m))
  · exact h D d no j (List.mem_of_mem_erase m)

private theorem Retains.done {F b L} (h : Retains F b L) (a : empty ∈ F) : L.length = 0 := by
  by_cases z : L = []
  · simp [z]
  obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil L z
  exact False.elim (h empty a (by simp [Sat,empty]) i m)

/-- Track the literals still common to positive and negative clauses.
Only the empty clause can cost a literal on both sides at once. -/
private theorem track {F G r e p q} (d : Derive F G r e)
    (hp : Retains F true (List.range p)) (hq : Retains F false (List.range q)) :
    p+q ≤ r+1 ∨ ∃ L M, L.Nodup ∧ M.Nodup ∧ Retains G true L ∧ Retains G false M ∧
      p+q ≤ r + L.length + M.length := by
  induction d with
  | start => exact Or.inr ⟨_,_,List.nodup_range,List.nodup_range,hp,hq,by simp⟩
  | ext x y z _ _ a t ih =>
    rcases ih with h | ⟨L,M,l,m,s,u,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨L,M,l,m,s.gate a t,u.gate a t,h⟩
  | @res G r e C D i _ c d _ _ ih =>
    rcases ih with h | ⟨L,M,l,m,s,u,h⟩
    · exact Or.inl (by omega)
    let R := resolve C D i
    have left := s.lose (R := R) (i := i) l c (fun _ a b => Or.inl ⟨a,b⟩)
    have right := u.lose (R := R) (i := i) m d (fun _ a b => Or.inr ⟨a,b⟩)
    have len (T : List Nat) : T.length ≤ (T.erase i).length + 1 := by
      rw [List.length_erase]; split <;> omega
    by_cases sat : Sat (fun _ => true) R
    · exact Or.inr ⟨_,_,l.erase i,m,left,u.keep sat,by have := len L; omega⟩
    by_cases sat' : Sat (fun _ => false) R
    · exact Or.inr ⟨_,_,l,m.erase i,s.keep sat',right,by have := len M; omega⟩
    have eq : R = empty := by
      funext a
      apply propext
      refine ⟨fun z => ?_,False.elim⟩
      cases a with
      | mk j b =>
        cases b
        · exact sat' ⟨_,z,rfl⟩
        · exact sat ⟨_,z,rfl⟩
    have a : empty ∈ R :: G := by simp [eq]
    have := left.done a
    have := right.done a
    have := len L
    have := len M
    exact Or.inl (by omega)

theorem polarity_lower {F p q k} (hp : Retains F true (List.range p))
    (hq : Retains F false (List.range q)) (proof : Refutes F k) : p+q-1 ≤ k := by
  obtain ⟨_,_,_,d,a,t⟩ := proof
  rcases track d hp hq with h | ⟨_,_,_,_,s,u,h⟩
  · omega
  · have := s.done a
    have := u.done a
    omega

end Beavers
