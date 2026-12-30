import Beavers.CoverChange

/-! Composition lets the search normalize one companion before
considering the other. Only one representative of each width is
needed for the first companion. -/
namespace Beavers.Small.Cover.Change

variable {n : Nat} {r s : Change}

theorem low (r : Change) (c i : Nat) (a : i < n) :
    (r.trans n c).testBit i = if r.neg i then c.testBit (n+r.ix i) else c.testBit (r.ix i) := by
  cases h : r.neg i <;> simp [trans,bits_at,show i < n+n by omega,src,a,h]

theorem high (r : Change) (c i : Nat) (a : i < n) :
    (r.trans n c).testBit (n+i) =
      if r.neg i then c.testBit (r.ix i) else c.testBit (n+r.ix i) := by
  cases h : r.neg i <;>
    simp [trans,bits_at,show n+i < n+n by omega,src,show ¬ n+i < n by omega,h]

/-- Compose two changes of coordinates when only the second can
exchange the two companions. -/
def thenChange (r s : Change) : Change :=
  ⟨fun i => r.ix (s.ix i),fun i => r.neg (s.ix i) != s.neg i,s.swap⟩

theorem good_then (a : r.Good n) (b : s.Good n) : (r.thenChange s).Good n := by
  constructor
  · intro i p
    have u := a.1 _ (List.mem_range.mpr (b.1 _ p).1)
    exact ⟨u.1,fun j q e => (b.1 _ p).2 _ q
      (u.2 _ (List.mem_range.mpr (b.1 _ q).1) e)⟩
  intro i p
  obtain ⟨j,q,v⟩ := a.2 i p
  obtain ⟨k,t,u⟩ := b.2 j q
  exact ⟨k,t,by simp [thenChange,u,v]⟩

theorem apply_then (r : Change) (b : s.Good n) (c : Nat) :
    (r.thenChange s).trans n c = s.trans n (r.trans n c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have pair (j) (m : j < n) :
      ((r.thenChange s).trans n c).testBit j = (s.trans n (r.trans n c)).testBit j ∧
      ((r.thenChange s).trans n c).testBit (n+j) = (s.trans n (r.trans n c)).testBit (n+j) := by
    have z := (b.1 j (List.mem_range.mpr m)).1
    rw [low _ _ _ m,low _ _ _ m,high _ _ _ m,high _ _ _ m,low _ _ _ z,high _ _ _ z]
    cases x : s.neg j <;> cases y : r.neg (s.ix j) <;> simp [thenChange,x,y]
  by_cases lt : i < n
  · exact (pair i lt).1
  by_cases hi : i < n+n
  · simpa [Nat.add_sub_of_le (Nat.le_of_not_gt lt)] using (pair (i-n) (by omega)).2
  simp [trans,bits_at,hi]

theorem injective (a : r.Good n) {x y : Nat} (u : x < 2^(n+n)) (v : y < 2^(n+n))
    (e : r.trans n x = r.trans n y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  have pair (j) (m : j < n) :
      x.testBit j = y.testBit j ∧ x.testBit (n+j) = y.testBit (n+j) := by
    obtain ⟨k,p,rfl⟩ := a.2 j (List.mem_range.mpr m)
    have t := List.mem_range.mp p
    have l := congrArg (fun c : Nat => c.testBit k) e
    have h := congrArg (fun c : Nat => c.testBit (n+k)) e
    simp only [low _ _ _ t] at l
    simp only [high _ _ _ t] at h
    cases z : r.neg k <;> simp [z] at l h <;> exact ⟨by assumption,by assumption⟩
  by_cases lt : i < n
  · exact (pair i lt).1
  by_cases hi : i < n+n
  · simpa [Nat.add_sub_of_le (Nat.le_of_not_gt lt)] using (pair (i-n) (by omega)).2
  rw [out_of_range u hi,out_of_range v hi]

/-- A change fixing the two leading signs takes a possible right
companion to another one. It preserves non-tautology, and injectivity
rules out collapsing a proper companion to the bare pair. -/
theorem right {y t} (a : r.Good (t+2)) (u : Right t y) (fix : r.trans (t+2) (rightPair t) = rightPair t) :
    Right t (r.trans (t+2) y) := by
  have keep (i : Nat) (m : (rightPair t).testBit i) : (r.trans (t+2) y).testBit i := by
    rw [← fix,trans,bits_at,Bool.and_eq_true] at m
    rw [trans,bits_at,Bool.and_eq_true]
    refine ⟨m.1,?_⟩
    have d := m.2
    simp only [rightPair,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at d
    rcases d with d | d
    · rw [← d]; exact u.2.2.1
    · rw [← d]; exact u.2.1
  have x := keep (t+1) (by simp [rightPair,Nat.testBit_or,Nat.testBit_two_pow])
  have z := keep (t+2+t) (by simp [rightPair,Nat.testBit_or,Nat.testBit_two_pow])
  have neq (i) : r.trans (t+2) y ≠ 2^i := by
    intro w
    rw [w,Nat.testBit_two_pow] at x z
    have := of_decide_eq_true x
    have := of_decide_eq_true z
    omega
  refine ⟨⟨bits_bound _ _,fun h => by simp [h] at x,?_⟩,z,x,?_⟩
  · intro j m
    have t := List.mem_range.mp m
    refine ⟨?_,neq _,neq _⟩
    rw [low _ _ _ t,high _ _ _ t]
    have h := (u.1.2.2 _ (List.mem_range.mpr (a.1 _ m).1)).1
    cases e : r.neg j <;> simp <;> grind
  · intro e
    exact u.2.2.2 (injective a u.1.1 (by
      rw [← fix]; exact bits_bound _ _) (e.trans fix.symm))

end Beavers.Small.Cover.Change
