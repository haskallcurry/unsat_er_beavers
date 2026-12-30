import Beavers.CoverDemand

/-! Pairwise exclusion for arbitrary cube sizes. Compare a face with
all possible neighbours at once, using the literal masks. Two
intersecting faces in a saturated input each have to fix at least
two coordinates left free by the other. -/
namespace Beavers.Small.Cover.Masks

def opposite (n j : Nat) := if j < n then j+n else j-n

variable (g : Masks)

def differences (c : Nat) (left : Bool) (j : Nat) :=
  if c.testBit j == left then
    if left then (2^g.size-1) ^^^ g.signs j else g.signs j
  else 0

def two (f : Nat → Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | j+1 => tally (two f j) (f j)

def clash (c : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => clash c j ||| (if c.testBit j then g.signs (opposite g.dim j) else 0)

def allowed (c : Nat) :=
  let n := g.dim + g.dim
  g.clash c n ||| ((two (g.differences c true) n).2 &&& (two (g.differences c false) n).2)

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

variable {g : Masks} (ok : g.Checked)

include ok in
private theorem clash_ok {c d i} (v : Valid g.dim d) (a : i < g.dim+g.dim)
    (x : c.testBit i) (y : d.testBit (opposite g.dim i)) : (g.clash c (g.dim+g.dim)).testBit (g.slot d) := by
  have r := (ok.sign v (j := opposite g.dim i) (by unfold opposite; split <;> omega)).trans y
  suffices aux : ∀ n, i < n → (g.clash c n).testBit (g.slot d) from aux _ a
  intro n lt
  induction n with
  | zero => omega
  | succ n ih =>
    rw [clash,Nat.testBit_or,Bool.or_eq_true]
    by_cases e : i = n
    · subst n; right; simpa [x] using r
    exact Or.inl (ih (by omega))

private def Disjoint (n c d : Nat) := ∃ i < n+n, c.testBit i ∧ d.testBit (opposite n i)

private theorem Disjoint.rev {n c d} (h : Disjoint n c d) : Disjoint n d c := by
  obtain ⟨i,m,p,q⟩ := h
  have e : opposite n (opposite n i) = i := by unfold opposite; split <;> split <;> omega
  exact ⟨opposite n i,by unfold opposite; split <;> omega,q,by rwa [e]⟩

private def Extra (n c d j : Nat) := j < n+n ∧ c.testBit j ∧ d.testBit j = false

/-- If d and c intersect but c has only one additional coordinate,
a private vertex of d realizing that coordinate would belong to c. -/
private theorem two_extra {n T c d} (pos : 0 < n) (h : Target n T) (m : c ∈ T) (w : d ∈ T)
    (ne : c ≠ d) (meet : ¬ Disjoint n c d) :
    ∃ i j, Extra n c d i ∧ Extra n c d j ∧ i ≠ j := by
  have miss (i) (mi : i < n+n) (no : d.testBit (opposite n i) = false)
      (only : ∀ j, Extra n c d j → j = i) : False := by
    obtain ⟨v,p,x,y⟩ : ∃ v < 2^n, Private n T d v ∧
        (if i < n then v.testBit i = true else v.testBit (i-n) = false) := by
      by_cases a : i < n
      · obtain ⟨v,p,x,y⟩ := (h.spans _ w i (List.mem_range.mpr a)).2
          (by simpa [opposite,a,Nat.add_comm] using no)
        exact ⟨v,p,x,by simpa [a]⟩
      obtain ⟨v,p,x,y⟩ := (h.spans _ w (i-n) (List.mem_range.mpr (by omega))).1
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
      by_cases e : d.testBit (n+j)
      · exact (x.1 _ r).2 e
      have eq := only (n+j) ⟨by omega,t,Bool.eq_false_iff.mpr e⟩
      subst i
      simpa [show ¬ n+j < n by omega] using y
  obtain ⟨i,a⟩ : ∃ i, Extra n c d i := by
    apply Classical.byContradiction
    intro no
    have t : ∀ i j, Extra n c d j → j = i := fun _ j x => False.elim (no ⟨j,x⟩)
    by_cases e : d.testBit 0
    · exact miss 0 (by omega) (by
        simpa [opposite,pos] using ((h.valid _ w).2.2 0 (List.mem_range.mpr pos)).1 e) (t 0)
    exact miss n (by omega) (by simp [opposite,e]) (t n)
  apply Classical.byContradiction
  intro no
  exact miss i a.1 (Bool.eq_false_iff.mpr (fun x => meet ⟨i,a.1,a.2.1,x⟩))
    (fun j b => Decidable.byContradiction fun p => no ⟨i,j,a,b,Ne.symm p⟩)

include ok in
theorem pair {db : Nat → Nat} (checked : ∀ i ∈ List.range g.size, db i = g.allowed (g.code i))
    {T c d} (h : Target g.dim T) (m : c ∈ T) (n : d ∈ T)
    (ne : c ≠ d) : (db (g.slot c)).testBit (g.slot d) := by
  have a := h.valid _ m
  have b := h.valid _ n
  rw [checked _ (List.mem_range.mpr (ok.index a).1),(ok.index a).2,allowed,
    Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
  by_cases meet : Disjoint g.dim c d
  · obtain ⟨_,i,x,y⟩ := meet
    exact Or.inl (clash_ok ok b i x y)
  right
  constructor
  · have f {i} (u : Extra g.dim c d i) : (g.differences c true i).testBit (g.slot d) := by
      simp only [differences,u.2.1,beq_self_eq_true,↓reduceIte,Nat.testBit_xor,
        Nat.testBit_two_pow_sub_one,decide_eq_true (ok.index b).1,ok.sign b u.1,u.2.2]
      rfl
    obtain ⟨i,j,x,y,z⟩ := two_extra ok.positive h m n ne meet
    exact two_ok x.1 y.1 z (f x) (f y)
  · have f {i} (u : Extra g.dim d c i) : (g.differences c false i).testBit (g.slot d) := by
      simp [differences,u.2.2,ok.sign b u.1,u.2.1]
    obtain ⟨i,j,x,y,z⟩ := two_extra ok.positive h n m (Ne.symm ne) (fun d => meet d.rev)
    exact two_ok x.1 y.1 z (f x) (f y)

end Beavers.Small.Cover.Masks
