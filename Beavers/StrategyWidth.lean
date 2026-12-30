import Beavers.LocalStrategy

/-! Any ordinary refutation contains a clause with many attainable
literals and no forced true literal. Otherwise we can answer the pivot,
select a falsified parent and forget all its irrelevant coordinates. -/
namespace Beavers.LocalStrategy
open Classical

variable {F G : CNF} {k n b r : Nat} {C D : Clause} {l : Lit} {v : Assignment}
  {S : List Nat} {s : LocalStrategy F k}

def signs (n : Nat) : List Lit :=
  (List.range n).map (fun i => (i,false)) ++ (List.range n).map (fun i => (i,true))

@[simp] theorem signs_length (n : Nat) : (signs n).length = 2*n := by
  simp [signs,Nat.two_mul]

@[simp] theorem mem_signs : l ∈ signs n ↔ l.1 < n := by
  obtain ⟨i,u⟩ := l
  cases u <;> simp [signs]

noncomputable def live (s : LocalStrategy F k) (n : Nat) (C : Clause) : List Lit :=
  (signs n).filter fun l => decide (C l ∧ s.Can l)

@[simp] theorem mem_live : l ∈ s.live n C ↔ l.1 < n ∧ C l ∧ s.Can l := by
  simp [live]

def Wide (s : LocalStrategy F k) (n b : Nat) (C : Clause) :=
  b ≤ (s.live n C).length ∧ ∀ l, C l → s.Can (negate l)

theorem Narrow.mono (h : Narrow F b) (le : b ≤ k) : Narrow F k := by
  intro C m
  obtain ⟨T,len,sub⟩ := h C m
  exact ⟨T,Nat.le_trans len le,sub⟩

private theorem drop {i : Nat} (a : s.good S v) (h : s.Miss S v (resolve C D i))
    (len : S.length < k) :
    ∃ T w, s.good T w ∧ (s.Miss T w C ∨ s.Miss T w D) := by
  obtain ⟨w,g,q⟩ := s.extend a len i
  have keep (l) (m : resolve C D i l) (c : s.Can l) :
      l.1 ∈ i::S ∧ w l.1 ≠ l.2 := by
    obtain ⟨t,z⟩ := h l m c
    exact ⟨List.mem_cons_of_mem _ t,by rw [← q _ t]; exact z⟩
  refine ⟨_,_,g,?_⟩
  cases e : w i
  · left
    intro l m c
    by_cases eq : l = (i,true)
    · subst l; simp [e]
    exact keep _ (Or.inl ⟨m,eq⟩) c
  right
  intro l m c
  by_cases eq : l = (i,false)
  · subst l; simp [e]
  exact keep _ (Or.inr ⟨m,eq⟩) c

private theorem trim (a : s.good S v) (h : s.Miss S v C) (pos : 0 < k)
    (le : b ≤ k) (bound : ∀ l, C l → l.1 < n) (small : ¬ s.Wide n b C) :
    ∃ T : List Nat, T.length < k ∧ s.good T v ∧ s.Miss T v C := by
  let T := (s.live n C).map Prod.fst
  have sub : T ⊆ S := by
    intro i m
    obtain ⟨l,c,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,u,t⟩ := mem_live.mp c
    exact (h l u t).1
  refine ⟨T,?_,s.down a sub,?_⟩
  · have u : (s.live n C).length < b :=
      Nat.lt_of_not_ge (fun ge => small ⟨ge,fun _ m => h.possible a pos m⟩)
    simpa [T] using Nat.lt_of_lt_of_le u le
  intro l m c
  exact ⟨List.mem_map.mpr ⟨l,mem_live.mpr ⟨bound _ m,m,c⟩,rfl⟩,(h l m c).2⟩

theorem derived_bound (d : Derive F G r 0) (f : Bounded F n) : Bounded G n := by
  generalize he : 0 = e at d
  induction d with
  | start => exact f
  | ext => contradiction
  | @res K _ _ C D i _ c m _ _ ih =>
    rintro j ⟨A,t,y,g⟩
    apply ih he
    rcases List.mem_cons.mp t with rfl | t
    · rcases g with ⟨h,_⟩ | ⟨h,_⟩
      · exact ⟨_,c,y,h⟩
      exact ⟨_,m,y,h⟩
    exact ⟨_,t,y,g⟩

private theorem sound (s : LocalStrategy F k) (pos : 0 < k) (le : b ≤ k)
    (f : Bounded F n) (w : Narrow F k) (d : Derive F G r 0)
    (small : ∀ C ∈ G, ¬ s.Wide n b C) :
    ∀ C ∈ G, ∀ T v, T.length < k → s.good T v → ¬ s.Miss T v C := by
  generalize he : 0 = e at d
  induction d with
  | start => exact fun _ m _ _ _ a h => h.input a w m
  | ext => contradiction
  | @res K _ _ C D i t c m _ _ ih =>
    have prev := ih (fun X h => small X (List.mem_cons_of_mem _ h)) he
    have skip (X) (o : X ∈ K) {T u} (a : s.good T u) (h : s.Miss T u X) : False := by
      have g : Bounded K n := derived_bound (he.symm ▸ t) f
      have bnd : ∀ l, X l → l.1 < n := fun l l0 => g l.1 ⟨X,o,l.2,l0⟩
      obtain ⟨U,len,j,q⟩ := trim a h pos le bnd (small _ (List.mem_cons_of_mem _ o))
      exact prev X o U u len j q
    intro X x T u len a h
    rcases List.mem_cons.mp x with rfl | x
    · obtain ⟨U,v,j,p | p⟩ := drop a h len
      · exact skip _ c j p
      exact skip _ m j p
    exact prev X x T u len a h

theorem wide (s : LocalStrategy F k) (pos : 0 < k) (le : b ≤ k)
    (f : Bounded F n) (w : Narrow F k) (d : Derive F G r 0) (a : empty ∈ G) :
    ∃ C ∈ G, s.Wide n b C := by
  apply byContradiction
  intro no
  obtain ⟨v,h⟩ := s.start
  exact sound s pos le f w d (fun C c p => no ⟨C,c,p⟩) empty a [] v pos h
    (fun _ m => False.elim m)

end Beavers.LocalStrategy
