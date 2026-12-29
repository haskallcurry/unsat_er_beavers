import Beavers.CoverHull
import Beavers.CoverTree

/-! Completeness of the finite cover search. At a node, L lists the
chosen clauses, and all remaining clauses of the target occur in opts.
The next uncovered vertex must belong to at least one of them. -/
namespace Beavers.Small.Cover
open Classical

def Private (T : List Nat) (c v : Nat) : Prop :=
  Hits c v ∧ ∀ d ∈ T, d ≠ c → ¬ Hits d v

structure Target (T : List Nat) : Prop where
  len : T.length = 8
  nd : T.Nodup
  valid : ∀ c ∈ T, Valid c
  cover : ∀ v < 32, ∃ c ∈ T, Hits c v
  spans : ∀ c ∈ T, Spans c (Private T c)
  twice : ∀ j < 10, ∃ c ∈ T, ∃ d ∈ T, c ≠ d ∧ c.testBit j ∧ d.testBit j

private theorem tallied {T : List Nat} (valid : ∀ c ∈ T, Valid c)
    (two : ∀ j < 10, ∃ c ∈ T, ∃ d ∈ T, c ≠ d ∧ c.testBit j ∧ d.testBit j) :
    (T.foldl tally (0,0)).2 = 1023 := by
  have bound (L : List Nat) (p : Nat × Nat) (a : p.1 < 2^10) (b : p.2 < 2^10)
      (u : ∀ c ∈ L, Valid c) : (L.foldl tally p).2 < 2^10 := by
    induction L generalizing p with
    | nil => exact b
    | cons c L ih =>
      have t := (u c List.mem_cons_self).1
      exact ih (tally p c) (Nat.or_lt_two_pow a t)
        (Nat.or_lt_two_pow b (Nat.and_lt_two_pow _ t)) (fun d m => u d (List.mem_cons_of_mem _ m))
  apply Nat.eq_of_testBit_eq
  intro j
  change _ = (2^10-1 : Nat).testBit j
  rw [Nat.testBit_two_pow_sub_one]
  by_cases a : j < 10
  · rw [decide_eq_true a]
    have aux (L : List Nat) (t : Nat × Nat) (p : t.2.testBit j ∨
        (t.1.testBit j ∧ ∃ c ∈ L, c.testBit j) ∨
        ∃ c ∈ L, ∃ d ∈ L, c ≠ d ∧ c.testBit j ∧ d.testBit j) :
        (L.foldl tally t).2.testBit j := by
      induction L generalizing t with
      | nil => simpa using p
      | cons c L ih =>
        apply ih
        simp only [tally,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
        rcases p with old | ⟨x,d,m,y⟩ | ⟨d,m,e,n,ne,x,y⟩
        · exact Or.inl (Or.inl old)
        · rcases List.mem_cons.mp m with rfl | m
          · exact Or.inl (Or.inr ⟨x,y⟩)
          · exact Or.inr (Or.inl ⟨Or.inl x,d,m,y⟩)
        · rcases List.mem_cons.mp m with rfl | dm
          · exact Or.inr (Or.inl ⟨Or.inr x,e,(List.mem_cons.mp n).resolve_left (Ne.symm ne),y⟩)
          rcases List.mem_cons.mp n with rfl | n
          · exact Or.inr (Or.inl ⟨Or.inr y,d,dm,x⟩)
          exact Or.inr (Or.inr ⟨d,dm,e,n,ne,x,y⟩)
    exact aux _ _ (Or.inr (Or.inr (two _ a)))
  · rw [decide_eq_false a]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bound T (0,0) (by decide)
      (by decide) valid) (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem visit_ok {act todo opts stream n} {P R : Nat → Prop} {Q : Prop}
    (has : ∃ i, P i) (sub : ∀ i, P i → R i)
    (all : ∀ i, P i → todo.testBit i)
    (w : ∀ i o s, R i → act i o s ≠ 0 → (∀ j, R j → o.testBit j) → Q)
    (h : visit act todo opts stream n ≠ 0) (ready : ∀ i, R i → opts.testBit i) : Q := by
  induction n generalizing todo opts stream with
  | zero =>
    rw [visit] at h
    obtain ⟨i,p⟩ := has
    have := all _ p
    by_cases z : todo = 0
    · simp [z] at this
    · simp [z] at h
  | succ n ih =>
    rw [visit] at h
    by_cases z : todo = 0
    · obtain ⟨i,p⟩ := has
      have := all _ p
      simp [z] at this
    simp only [beq_eq_false_iff_ne.mpr z,Bool.false_eq_true,↓reduceIte] at h
    have ne : act (first todo) opts stream ≠ 0 := by
      intro t
      simp [t] at h
    simp only [beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,↓reduceIte] at h
    by_cases p : R (first todo)
    · exact w _ _ _ p ne ready
    apply ih _ h
    · intro i q
      have u : first todo ≠ i := by rintro rfl; contradiction
      simp [Nat.testBit_xor,u,ready _ q]
    · intro i q
      have u : first todo ≠ i := by rintro rfl; exact p (sub _ q)
      simp [Nat.testBit_xor,u,all _ q]

namespace Target

variable {T : List Nat} (h : Target T)
include h

theorem private_vertex {c} (m : c ∈ T) : ∃ v < 32, Private T c v := by
  have a : 0 ∈ List.range 5 := by decide
  obtain ⟨x,y⟩ := h.spans _ m _ a
  by_cases p : c.testBit 0
  · obtain ⟨v,u,g,_⟩ := y (((h.valid _ m).2.2 _ a).1 p)
    exact ⟨v,u,g⟩
  obtain ⟨v,u,g,_⟩ := x (Bool.eq_false_iff.mpr p)
  exact ⟨v,u,g⟩

private theorem apart {c d} (m : c ∈ T) (n : d ∈ T) (ne : c ≠ d) :
    hull (face (slot c) &&& (4294967295 ^^^ face (slot d))) = c := by
  have t := h.valid _ m
  have u := h.valid _ n
  apply hull_eq t
  · exact Nat.lt_of_le_of_lt Nat.and_le_left (show face (slot c) < 2^32 from
      Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
  · intro v a p
    exact (t.hit_iff a).mp (Bool.and_eq_true_iff.mp ((Nat.testBit_and ..) ▸ p)).1
  apply (h.spans _ m).mono
  intro v a p
  have q := (t.hit_iff a).mpr p.1
  have b := Bool.eq_false_iff.mpr (fun x => p.2 d n (Ne.symm ne) ((u.hit_iff a).mp x))
  simp [Nat.testBit_and,Nat.testBit_xor,univ a,q,b]

private theorem pair {c d} (m : c ∈ T) (n : d ∈ T) (ne : c ≠ d) :
    (load db (slot c)).testBit (slot d) :=
  (h.valid _ m).pair (h.valid _ n) (h.apart m n ne) (h.apart n m (Ne.symm ne))

theorem open_iff {L : List Nat} (sub : L ⊆ T) {v} (lt : v < 32) :
    (uncovered L).testBit v ↔ ∀ d ∈ L, ¬ Hits d v := by
  induction L with
  | nil => simp [uncovered,univ lt]
  | cons c L ih =>
    have u := ih (List.cons_subset.mp sub).2
    have x := (h.valid _ (List.cons_subset.mp sub).1).hit_iff lt
    rw [show uncovered (c :: L) = uncovered L &&& (4294967295 ^^^ face (slot c)) from rfl]
    simp [Nat.testBit_and,Nat.testBit_xor,univ lt,u,← x,and_comm]

theorem fresh {L : List Nat} (sub : L ⊆ T) {c} (m : c ∈ T) (n : c ∉ L) :
    Spans c (fun v => (uncovered L).testBit v) := by
  apply (h.spans _ m).mono
  intro v a p
  exact (h.open_iff sub a).mpr (fun d b => p.2 d (sub b) (by rintro rfl; contradiction))

theorem missing {L : List Nat} (sub : L ⊆ T) (small : L.length < 8) :
    uncovered L ≠ 0 := by
  have ex : ∃ c ∈ T, c ∉ L := by
    apply byContradiction
    intro no
    have t : T ⊆ L := fun c a => byContradiction (fun n => no ⟨c,a,n⟩)
    have := h.nd.length_le_of_subset t
    rw [h.len] at this; omega
  obtain ⟨c,m,n⟩ := ex
  obtain ⟨v,a,p⟩ := h.private_vertex m
  have t := (h.open_iff sub a).mpr (fun d b => p.2 d (sub b) (by rintro rfl; contradiction))
  intro e; simp [e] at t

theorem last {L : List Nat} (sub : L ⊆ T) (len : L.length = 7) (nd : L.Nodup) :
    let c := hull (uncovered L)
    c ∈ T ∧ c ∉ L ∧ T ⊆ c :: L := by
  obtain ⟨c,m,n⟩ : ∃ c ∈ T, c ∉ L := by
    apply byContradiction
    intro no
    have t : T ⊆ L := fun c a => byContradiction (fun u => no ⟨c,a,u⟩)
    have := h.nd.length_le_of_subset t
    rw [h.len] at this; omega
  have all : T ⊆ c :: L := by
    intro d y
    apply byContradiction
    intro no
    have u : (d :: c :: L).Nodup := List.nodup_cons.mpr ⟨no,List.nodup_cons.mpr ⟨n,nd⟩⟩
    have t := u.length_le_of_subset (List.cons_subset.mpr ⟨y,List.cons_subset.mpr ⟨m,sub⟩⟩)
    rw [List.length_cons,List.length_cons,len,h.len] at t; contradiction
  have bound (R) : uncovered R < 2^32 := by
    induction R with
    | nil => decide
    | cons c R ih => exact Nat.lt_of_le_of_lt Nat.and_le_left ih
  have e : hull (uncovered L) = c := hull_eq (h.valid _ m) (bound _) (by
    intro v a p
    obtain ⟨d,y,x⟩ := h.cover v a
    have eq := (List.mem_cons.mp (all y)).resolve_right (fun b => (h.open_iff sub a).mp p _ b x)
    exact eq ▸ x) (h.fresh sub m n)
  simp only [e]
  exact ⟨m,n,all⟩

private theorem exhaustive {L : List Nat} {n opts stream B F A}
    (sup : ∀ c ∈ T, Supplied B F A c)
    (len : L.length + n + 1 = 8) (sub : L ⊆ T) (nd : L.Nodup)
    (active : ∀ c ∈ T, c ∉ L → opts.testBit (slot c))
    (ok : search L (uncovered L) opts stream n ≠ 0) : Prove F A 10 := by
  induction n generalizing L opts stream with
  | zero =>
    have nz := h.missing sub (by omega)
    obtain ⟨m,u,all⟩ := h.last sub (by omega) nd
    let c := hull (uncovered L)
    have incl : c :: L ⊆ T := List.cons_subset.mpr ⟨m,sub⟩
    have t : (L.foldl tally (c,0)).2 = 1023 := by
      have z := tallied (T := c :: L) (fun j a => h.valid j (incl a)) (by
        intro j b
        obtain ⟨x,p,y,q,d,f,g⟩ := h.twice j b
        exact ⟨x,all p,y,all q,d,f,g⟩)
      simpa only [List.foldl_cons,tally,Nat.zero_or,Nat.zero_and] using z
    rw [search] at ok
    have a := active _ m u
    change (L.foldl tally (hull (uncovered L),0)).2 = 1023 at t
    simp only [beq_eq_false_iff_ne.mpr nz,a,Bool.not_true,Bool.or_false,Bool.false_eq_true,
      ↓reduceIte,t,bne_self_eq_false] at ok
    split at ok
    · exact testTree_sound (L := c :: L) (fun j p => sup _ (incl p)) (by assumption)
    · contradiction
  | succ n ih =>
    have nz := h.missing sub (by omega)
    rw [search] at ok
    simp only [beq_eq_false_iff_ne.mpr nz,Bool.false_eq_true,↓reduceIte] at ok
    let v := stream &&& 31
    have lt : v < 32 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have open_ : (uncovered L).testBit v := by
      apply Decidable.byContradiction
      intro contra
      have b := Bool.eq_false_iff.mpr contra
      unfold v at b
      simp only [b,Bool.not_false,↓reduceIte,ne_eq,not_true_eq_false] at ok
    have free := (h.open_iff sub lt).mp open_
    unfold v at open_
    simp only [open_,Bool.not_true,Bool.false_eq_true,↓reduceIte] at ok
    let P (i) := ∃ c ∈ T, Hits c v ∧ slot c = i
    have has : ∃ i, P i := by
      obtain ⟨c,m,p⟩ := h.cover v lt
      exact ⟨_,c,m,p,rfl⟩
    have ready (i) (p : P i) : opts.testBit i := by
      obtain ⟨c,m,t,rfl⟩ := p
      exact active c m (fun u => free _ u t)
    -- Every unchosen clause of the target remains available in the
    -- first sibling whose chosen clause belongs to that target.
    let R (i) := ∃ c ∈ T, c ∉ L ∧ slot c = i
    apply visit_ok (P := P) (R := R) has _ _ _ ok
    · rintro _ ⟨c,m,u,rfl⟩
      exact active c m u
    · rintro _ ⟨c,m,t,rfl⟩
      exact ⟨c,m,fun u => free _ u t,rfl⟩
    · intro i p
      have a := ready i p
      obtain ⟨c,m,t,rfl⟩ := p
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨(h.valid _ m).in_through lt t,a⟩
    · rintro _ o s ⟨c,m,u,rfl⟩ y rd
      rw [(h.valid _ m).index.2] at y
      apply ih (L := c :: L) (opts := o &&& load db (slot c)) (stream := s)
        (by rw [List.length_cons]; omega) (List.cons_subset.mpr ⟨m,sub⟩)
        (List.nodup_cons.mpr ⟨u,nd⟩) _ y
      intro d p q
      simp only [List.mem_cons,not_or] at q
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨rd _ ⟨d,p,q.2,rfl⟩,h.pair m p (Ne.symm q.1)⟩

theorem solve {L : List Nat} {stream B F A} (sup : ∀ c ∈ T, Supplied B F A c)
    (len : L.length = 3) (sub : L ⊆ T) (nd : L.Nodup) (ok : check L stream) :
    Prove F A 10 := by
  apply h.exhaustive (opts := allowed L) (stream := stream) (n := 4) sup (by omega) sub nd
  · intro c m u
    clear len nd ok
    induction L with
    | nil =>
      change (2^232-1 : Nat).testBit (slot c) = true
      rw [Nat.testBit_two_pow_sub_one,decide_eq_true (h.valid _ m).index.1]
    | cons d L ih =>
      simp only [List.mem_cons,not_or] at u
      obtain ⟨ne,w⟩ := u
      obtain ⟨p,q⟩ := List.cons_subset.mp sub
      change (allowed L &&& load db (slot d)).testBit _ = true
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨ih q w,h.pair p m (Ne.symm ne)⟩
  · exact (eq_of_beq ok) ▸ (by decide : (1 : Nat) ≠ 0)

end Target
end Beavers.Small.Cover
