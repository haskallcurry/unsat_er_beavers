import Beavers.CoverSixMasks

/-! Pairwise exclusion for the six-cube. Compare a fixed face with
all 716 possible neighbours at once, using the literal masks. Two
intersecting faces in a saturated input each have to fix at least
two coordinates left free by the other. -/
namespace Beavers.Small.Cover.Six

def opposite (j : Nat) := if j < 6 then j+6 else j-6

def differences (c : Nat) (left : Bool) (j : Nat) :=
  if c.testBit j == left then
    if left then (2^716-1) ^^^ load literals j else load literals j
  else 0

def two (f : Nat → Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | j+1 => tally (two f j) (f j)

def clash (c : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => clash c j ||| (if c.testBit j then load literals (opposite j) else 0)

def allowed (c : Nat) :=
  clash c 12 ||| ((two (differences c true) 12).2 &&& (two (differences c false) 12).2)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16000 in
theorem checked_pairs : ∀ i ∈ List.range 716, load db i = allowed (code i) := by decide +kernel

private theorem two_ok {f : Nat → Nat} {s i j n} (a : i < n) (b : j < n) (ne : i ≠ j)
    (x : (f i).testBit s) (y : (f j).testBit s) : (two f n).2.testBit s := by
  have first {i n} (m : i < n) (p : (f i).testBit s) : (two f n).1.testBit s := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [two]
      simp only [tally,Nat.testBit_or,Bool.or_eq_true]
      by_cases e : i = n
      · exact Or.inr (e ▸ p)
      exact Or.inl (ih (by omega))
  induction n with
  | zero => omega
  | succ n ih =>
    rw [two]
    simp only [tally,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
    by_cases p : i = n
    · exact Or.inr ⟨first (by omega : j < n) y,p ▸ x⟩
    by_cases q : j = n
    · exact Or.inr ⟨first (by omega : i < n) x,q ▸ y⟩
    exact Or.inl (ih (by omega) (by omega))

private theorem clash_ok {c d i} (v : Valid 6 d) (a : i < 12)
    (x : c.testBit i) (y : d.testBit (opposite i)) : (clash c 12).testBit (slot d) := by
  have r := (sign v (j := opposite i) (by unfold opposite; split <;> omega)).trans y
  suffices aux : ∀ n, i < n → (clash c n).testBit (slot d) from aux _ a
  intro n lt
  induction n with
  | zero => omega
  | succ n ih =>
    rw [clash,Nat.testBit_or,Bool.or_eq_true]
    by_cases e : i = n
    · subst n; right; simpa [x] using r
    exact Or.inl (ih (by omega))

private def Disjoint (c d : Nat) := ∃ i < 12, c.testBit i ∧ d.testBit (opposite i)

private theorem Disjoint.rev {c d} (h : Disjoint c d) : Disjoint d c := by
  obtain ⟨i,m,p,q⟩ := h
  have e : opposite (opposite i) = i := by unfold opposite; split <;> split <;> omega
  exact ⟨opposite i,by unfold opposite; split <;> omega,q,by rwa [e]⟩

private def Extra (c d j : Nat) := j < 12 ∧ c.testBit j ∧ d.testBit j = false

/-- If d and c intersect but c has only one additional coordinate,
a private vertex of d realizing that coordinate would belong to c. -/
private theorem two_extra {T c d} (h : Target 6 T) (m : c ∈ T) (n : d ∈ T)
    (ne : c ≠ d) (meet : ¬ Disjoint c d) :
    ∃ i j, Extra c d i ∧ Extra c d j ∧ i ≠ j := by
  have miss (i) (mi : i < 12) (no : d.testBit (opposite i) = false)
      (only : ∀ j, Extra c d j → j = i) : False := by
    obtain ⟨v,p,x,y⟩ : ∃ v < 64, Private 6 T d v ∧
        (if i < 6 then v.testBit i = true else v.testBit (i-6) = false) := by
      by_cases a : i < 6
      · obtain ⟨v,p,x,y⟩ := (h.spans _ n i (List.mem_range.mpr a)).2
          (by simpa [opposite,a,Nat.add_comm] using no)
        exact ⟨v,p,x,by simpa [a]⟩
      obtain ⟨v,p,x,y⟩ := (h.spans _ n (i-6) (List.mem_range.mpr (by omega))).1
        (by simpa [opposite,a] using no)
      exact ⟨v,p,x,by simpa [a]⟩
    apply x.2 _ m ne
    intro j r
    have := List.mem_range.mp r
    constructor
    · intro t
      by_cases e : d.testBit j
      · exact (x.1 _ r).1 e
      have eq := only j ⟨by omega,t,Bool.eq_false_iff.mpr e⟩
      subst i; simpa [List.mem_range.mp r] using y
    · intro t
      by_cases e : d.testBit (6+j)
      · exact (x.1 _ r).2 e
      have eq := only (6+j) ⟨by omega,t,Bool.eq_false_iff.mpr e⟩
      subst i
      simpa [show ¬ 6+j < 6 by omega] using y
  obtain ⟨i,a⟩ : ∃ i, Extra c d i := by
    apply Classical.byContradiction
    intro no
    have t : ∀ i j, Extra c d j → j = i := fun _ j x => False.elim (no ⟨j,x⟩)
    by_cases e : d.testBit 0
    · exact miss 0 (by decide) (((h.valid _ n).2.2 0 (by decide)).1 e) (t 0)
    exact miss 6 (by decide) (Bool.eq_false_iff.mpr e) (t 6)
  apply Classical.byContradiction
  intro no
  exact miss i a.1 (Bool.eq_false_iff.mpr (fun x => meet ⟨i,a.1,a.2.1,x⟩))
    (fun j b => Decidable.byContradiction fun p => no ⟨i,j,a,b,Ne.symm p⟩)

theorem pair {T c d} (h : Target 6 T) (m : c ∈ T) (n : d ∈ T)
    (ne : c ≠ d) : (load db (slot c)).testBit (slot d) := by
  have a := h.valid _ m
  have b := h.valid _ n
  rw [checked_pairs _ (List.mem_range.mpr (index_ok a).1),(index_ok a).2,allowed,
    Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
  by_cases meet : Disjoint c d
  · obtain ⟨_,i,x,y⟩ := meet
    exact Or.inl (clash_ok b i x y)
  right
  constructor
  · have f {i} (u : Extra c d i) : (differences c true i).testBit (slot d) := by
      simp only [differences,u.2.1,beq_self_eq_true,↓reduceIte,Nat.testBit_xor,
        Nat.testBit_two_pow_sub_one,decide_eq_true (index_ok b).1,sign b u.1,u.2.2]
      rfl
    obtain ⟨i,j,x,y,z⟩ := two_extra h m n ne meet
    exact two_ok x.1 y.1 z (f x) (f y)
  · have f {i} (u : Extra d c i) : (differences c false i).testBit (slot d) := by
      simp [differences,u.2.2,sign b u.1,u.2.1]
    obtain ⟨i,j,x,y,z⟩ := two_extra h n m (Ne.symm ne) (fun d => meet d.rev)
    exact two_ok x.1 y.1 z (f x) (f y)

end Beavers.Small.Cover.Six
