import Beavers.Core

/-! Local assignment strategies for resolution. The coordinates in the
list S are the only ones a reply promises to preserve. An assignment can
be forgotten on any subset and extended by one coordinate within budget. -/
namespace Beavers

def Agrees (S : List Nat) (v w : Assignment) := ∀ i ∈ S, v i = w i

structure LocalStrategy (F : CNF) (k : Nat) where
  good : List Nat → Assignment → Prop
  start : ∃ v, good [] v
  down : ∀ {S T v}, good S v → T ⊆ S → good T v
  extend : ∀ {S v}, good S v → S.length < k → ∀ i,
    ∃ w, good (i :: S) w ∧ Agrees S v w
  safe : ∀ {S v}, good S v → ∀ C ∈ F, (∀ l, C l → l.1 ∈ S) → Sat v C

namespace LocalStrategy
open Classical

variable {F : CNF} {k : Nat} {C : Clause} {l : Lit} {v : Assignment} {S T : List Nat}

def Can (s : LocalStrategy F k) (l : Lit) := ∃ v, s.good [l.1] v ∧ v l.1 = l.2

theorem can_of_mem (s : LocalStrategy F k) (h : s.good S v) (m : l.1 ∈ S)
    (e : v l.1 = l.2) : s.Can l :=
  ⟨v,s.down h (by simpa using m),e⟩

/-- Pin one attainable sign while spending a single position. -/
def pin (s : LocalStrategy F (k+1)) (l : Lit) (p : s.Can l) : LocalStrategy F k where
  good S v := s.good (l.1 :: S) v ∧ v l.1 = l.2
  start := p
  down h sub := ⟨s.down h.1 (List.cons_subset_cons _ sub),h.2⟩
  extend := by
    intro S v h len i
    obtain ⟨w,a,b⟩ := s.extend h.1 (by simp [len]) i
    refine ⟨w,⟨s.down a ?_,(b _ List.mem_cons_self).symm.trans h.2⟩,
      fun j m => b j (List.mem_cons_of_mem _ m)⟩
    intro j m
    simp only [List.mem_cons] at m ⊢
    grind
  safe := by
    intro S v h C m sub
    exact s.safe h.1 C m (fun a z => List.mem_cons_of_mem _ (sub a z))

theorem pin_can {s : LocalStrategy F (k+1)} {p : s.Can l} {a}
    (h : (s.pin l p).Can a) : s.Can a := by
  obtain ⟨v,⟨g,_⟩,e⟩ := h
  exact ⟨v,s.down g (List.subset_cons_of_subset _ (List.Subset.refl _)),e⟩

theorem pin_fixed (s : LocalStrategy F (k+1)) (l : Lit) (p : s.Can l) :
    ¬ (s.pin l p).Can (negate l) := by
  rintro ⟨v,⟨_,e⟩,n⟩
  simp [negate,e] at n

theorem extend_list (s : LocalStrategy F k) (h : s.good S v)
    (len : T.length + S.length ≤ k) :
    ∃ w, s.good (T ++ S) w ∧ Agrees S v w := by
  induction T with
  | nil => exact ⟨v,h,fun _ _ => rfl⟩
  | cons i T ih =>
    rw [List.length_cons] at len
    obtain ⟨u,a,b⟩ := ih (by omega)
    obtain ⟨w,g,q⟩ := s.extend a (by rw [List.length_append]; omega) i
    exact ⟨w,g,fun j m => (b _ m).trans (q _ (List.mem_append_right _ m))⟩

private theorem partition {α} (T : List α) (p : α → Bool) :
    (T.filter p).length + (T.filter (fun i => !(p i))).length = T.length := by
  induction T with
  | nil => rfl
  | cons i T ih => cases h : p i <;> simp [h] <;> omega

/-- Change the set of queried variables, keeping the values common to both. -/
theorem move (s : LocalStrategy F k) (h : s.good S v) (len : T.length ≤ k) :
    ∃ w, s.good T w ∧ ∀ i ∈ T, i ∈ S → v i = w i := by
  let p := fun i => decide (i ∈ S)
  have a : T.filter p ⊆ S := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  obtain ⟨w,g,q⟩ := s.extend_list (T := T.filter (fun i => !(p i))) (s.down h a)
    (by rw [Nat.add_comm,partition]; exact len)
  refine ⟨w,s.down g ?_,fun i m n => q _ (List.mem_filter.mpr ⟨m,decide_eq_true n⟩)⟩
  intro i m
  cases b : p i <;> simp [m,b]

/-- Every variable in the input clause belongs to some list of size ≤ b. -/
def Narrow (F : CNF) (b : Nat) :=
  ∀ C ∈ F, ∃ T : List Nat, T.length ≤ b ∧ ∀ l, C l → l.1 ∈ T

/-- The assigned coordinates falsify every literal that could still be true.
This also accounts for literals forced false by the local strategy. -/
def Miss (s : LocalStrategy F k) (S : List Nat) (v : Assignment) (C : Clause) :=
  ∀ l, C l → s.Can l → l.1 ∈ S ∧ v l.1 ≠ l.2

theorem Miss.possible {s : LocalStrategy F k} (h : s.Miss S v C) (a : s.good S v)
    (pos : 0 < k) (c : C l) : s.Can (negate l) := by
  by_cases m : s.Can l
  · have z := h l c m
    exact s.can_of_mem a z.1 (Bool.eq_not_of_ne z.2)
  obtain ⟨u,g⟩ := s.start
  obtain ⟨w,t,_⟩ := s.extend g pos l.1
  exact ⟨w,t,Bool.eq_not_of_ne (fun eq => m ⟨w,t,eq⟩)⟩

theorem Miss.input {s : LocalStrategy F k} (h : s.Miss S v C) (a : s.good S v)
    (small : Narrow F k) (m : C ∈ F) : False := by
  obtain ⟨T,len,sub⟩ := small _ m
  obtain ⟨w,g,q⟩ := s.move a len
  obtain ⟨l,c,e⟩ := s.safe g C m sub
  have z := h l c (s.can_of_mem g (sub l c) e)
  exact z.2 ((q _ (sub l c) z.1).trans e)

end LocalStrategy
end Beavers
