import Beavers.CoverHull
import Beavers.CoverTree

/-! Completeness of the finite cover search. At a node, L lists the
chosen clauses, and all remaining clauses of the target occur in opts.
The next uncovered vertex must belong to at least one of them. -/
namespace Beavers.Small.Cover
open Classical

structure Verified (g : Grid) (cost : Nat) : Prop where
  positive : 0 < g.d
  index : ∀ {c}, Valid g.d c → g.slot c < g.size ∧ g.code (g.slot c) = c
  bounded : ∀ {c}, Valid g.d c → g.face (g.slot c) < 2^(2^g.d)
  hit : ∀ {c v}, Valid g.d c → v < 2^g.d → ((g.face (g.slot c)).testBit v ↔ Hits g.d c v)
  hull : IsHull g.d g.hull
  pair : ∀ {c d}, Valid g.d c → Valid g.d d →
    g.hull (g.face (g.slot c) &&& (cubeMask g.d ^^^ g.face (g.slot d))) = c →
    g.hull (g.face (g.slot d) &&& (cubeMask g.d ^^^ g.face (g.slot c))) = d →
    (g.allowedWith (g.slot c)).testBit (g.slot d)
  choose : ∀ {T L} {opts stream k : Nat}, Target g.d T → L ⊆ T → L.Nodup →
    L.length + k = T.length →
    (∀ v < 2^g.d, (g.uncovered L).testBit v ↔ ∀ c ∈ L, ¬ Hits g.d c v) →
    (∀ c ∈ T, c ∉ L → opts.testBit (g.slot c)) →
    (g.query L (g.uncovered L) opts stream k).2 ≠ 0 →
    ∃ c ∈ T, c ∉ L ∧ (g.query L (g.uncovered L) opts stream k).1.testBit (g.slot c)
  leaf : ∀ {B A F L stream}, (∀ c ∈ L, Supplied g.d B F A c) →
    g.certify L stream ≠ 0 → Prove F A cost

private theorem tallied {n} {T : List Nat} (valid : ∀ c ∈ T, Valid n c)
    (two : ∀ j < (n+n), ∃ c ∈ T, ∃ d ∈ T, c ≠ d ∧ c.testBit j ∧ d.testBit j) :
    (T.foldl tally (0,0)).2 = 2^(n+n)-1 := by
  have bound (L : List Nat) (p : Nat × Nat) (a : p.1 < 2^(n+n)) (b : p.2 < 2^(n+n))
      (u : ∀ c ∈ L, Valid n c) : (L.foldl tally p).2 < 2^(n+n) := by
    induction L generalizing p with
    | nil => exact b
    | cons c L ih =>
      have t := (u c List.mem_cons_self).1
      exact ih (tally p c) (Nat.or_lt_two_pow a t)
        (Nat.or_lt_two_pow b (Nat.and_lt_two_pow _ t)) (fun d m => u d (List.mem_cons_of_mem _ m))
  apply Nat.eq_of_testBit_eq
  intro j
  change _ = (2^(n+n)-1 : Nat).testBit j
  rw [Nat.testBit_two_pow_sub_one]
  by_cases a : j < (n+n)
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
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bound T (0,0) (Nat.two_pow_pos _)
      (Nat.two_pow_pos _) valid) (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem visit_ok {first act todo opts stream n} {P R : Nat → Prop} {Q : Prop}
    (has : ∃ i, P i) (sub : ∀ i, P i → R i)
    (all : ∀ i, P i → todo.testBit i)
    (w : ∀ i o s, R i → act i o s ≠ 0 → (∀ j, R j → o.testBit j) → Q)
    (h : visit first act todo opts stream n ≠ 0) (ready : ∀ i, R i → opts.testBit i) : Q := by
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

namespace Verified

variable {g : Grid} {cost} (r : Verified g cost) {T : List Nat} (h : Target g.d T)
include r h

theorem private_vertex {c} (m : c ∈ T) : ∃ v < 2^g.d, Private g.d T c v := by
  have a : 0 ∈ List.range g.d := List.mem_range.mpr r.positive
  obtain ⟨x,y⟩ := h.spans _ m _ a
  by_cases p : c.testBit 0
  · obtain ⟨v,u,g,_⟩ := y (((h.valid _ m).2.2 _ a).1 p)
    exact ⟨v,u,g⟩
  obtain ⟨v,u,g,_⟩ := x (Bool.eq_false_iff.mpr p)
  exact ⟨v,u,g⟩

private theorem apart {c d} (m : c ∈ T) (n : d ∈ T) (ne : c ≠ d) :
    g.hull (g.face (g.slot c) &&& (cubeMask g.d ^^^ g.face (g.slot d))) = c := by
  have t := h.valid _ m
  have u := h.valid _ n
  apply r.hull t
  · exact Nat.lt_of_le_of_lt Nat.and_le_left (r.bounded t)
  · intro v a p
    rw [Nat.testBit_and,Bool.and_eq_true] at p
    exact (r.hit t a).mp p.1
  apply (h.spans _ m).mono
  intro v a p
  have q := (r.hit t a).mpr p.1
  have b := Bool.eq_false_iff.mpr (fun x => p.2 d n (Ne.symm ne) ((r.hit u a).mp x))
  simp [Nat.testBit_and,Nat.testBit_xor,univ a,q,b]

private theorem together {c d} (m : c ∈ T) (n : d ∈ T) (ne : c ≠ d) :
    (g.allowedWith (g.slot c)).testBit (g.slot d) :=
  r.pair (h.valid _ m) (h.valid _ n) (r.apart h m n ne) (r.apart h n m (Ne.symm ne))

theorem open_iff {L : List Nat} (sub : L ⊆ T) {v} (lt : v < (2^g.d)) :
    (g.uncovered L).testBit v ↔ ∀ d ∈ L, ¬ Hits g.d d v := by
  induction L with
  | nil => simp [Grid.uncovered,univ lt]
  | cons c L ih =>
    have u := ih (List.cons_subset.mp sub).2
    have x := r.hit (h.valid _ (List.cons_subset.mp sub).1) lt
    rw [show g.uncovered (c :: L) = g.uncovered L &&& (cubeMask g.d ^^^ g.face (g.slot c)) from rfl]
    simp [Nat.testBit_and,Nat.testBit_xor,univ lt,u,← x,and_comm]

theorem fresh {L : List Nat} (sub : L ⊆ T) {c} (m : c ∈ T) (n : c ∉ L) :
    Spans g.d c (fun v => (g.uncovered L).testBit v) := by
  apply (h.spans _ m).mono
  intro v a p
  exact (r.open_iff h sub a).mpr (fun d b => p.2 d (sub b) (by rintro rfl; contradiction))

theorem missing {L : List Nat} (sub : L ⊆ T) (small : L.length < T.length) :
    g.uncovered L ≠ 0 := by
  have ex : ∃ c ∈ T, c ∉ L := by
    apply byContradiction
    intro no
    have t : T ⊆ L := fun c a => byContradiction (fun n => no ⟨c,a,n⟩)
    have := h.nd.length_le_of_subset t
    omega
  obtain ⟨c,m,n⟩ := ex
  obtain ⟨v,a,p⟩ := r.private_vertex h m
  have t := (r.open_iff h sub a).mpr (fun d b => p.2 d (sub b) (by rintro rfl; contradiction))
  intro e; simp [e] at t

theorem last {L : List Nat} (sub : L ⊆ T) (len : L.length + 1 = T.length) (nd : L.Nodup) :
    let c := g.hull (g.uncovered L)
    c ∈ T ∧ c ∉ L ∧ T ⊆ c :: L := by
  obtain ⟨c,m,n⟩ : ∃ c ∈ T, c ∉ L := by
    apply byContradiction
    intro no
    have t : T ⊆ L := fun c a => byContradiction (fun u => no ⟨c,a,u⟩)
    have := h.nd.length_le_of_subset t
    omega
  have all : T ⊆ c :: L := by
    intro d y
    apply byContradiction
    intro no
    have u : (d :: c :: L).Nodup := List.nodup_cons.mpr ⟨no,List.nodup_cons.mpr ⟨n,nd⟩⟩
    have t := u.length_le_of_subset (List.cons_subset.mpr ⟨y,List.cons_subset.mpr ⟨m,sub⟩⟩)
    rw [List.length_cons,List.length_cons,len] at t; omega
  have bound (R) : g.uncovered R < 2^(2^g.d) := by
    induction R with
    | nil => exact cubeMask_lt _
    | cons c R ih => exact Nat.lt_of_le_of_lt Nat.and_le_left ih
  have e : g.hull (g.uncovered L) = c := r.hull (h.valid _ m) (bound _) (by
    intro v a p
    obtain ⟨d,y,x⟩ := h.cover v a
    have eq := (List.mem_cons.mp (all y)).resolve_right (fun b => (r.open_iff h sub a).mp p _ b x)
    exact eq ▸ x) (r.fresh h sub m n)
  simp only [e]
  exact ⟨m,n,all⟩

private theorem exhaustive {L : List Nat} {n opts stream B F A}
    (sup : ∀ c ∈ T, Supplied g.d B F A c)
    (len : L.length + n + 1 = T.length) (sub : L ⊆ T) (nd : L.Nodup)
    (active : ∀ c ∈ T, c ∉ L → opts.testBit (g.slot c))
    (ok : g.search L (g.uncovered L) opts stream n ≠ 0) : Prove F A cost := by
  induction n generalizing L opts stream with
  | zero =>
    have nz := r.missing h sub (by omega)
    obtain ⟨m,u,all⟩ := r.last h sub (by omega) nd
    let c := g.hull (g.uncovered L)
    have incl : c :: L ⊆ T := List.cons_subset.mpr ⟨m,sub⟩
    have t : (L.foldl tally (c,0)).2 = 2^(g.d+g.d)-1 := by
      have z := tallied (n := g.d) (T := c :: L) (fun j a => h.valid j (incl a)) (by
        intro j b
        obtain ⟨x,p,y,q,d,f,v⟩ := h.twice j b
        exact ⟨x,all p,y,all q,d,f,v⟩)
      simpa only [List.foldl_cons,tally,Nat.zero_or,Nat.zero_and] using z
    rw [Grid.search] at ok
    have a := active _ m u
    unfold c at t
    simp only [beq_eq_false_iff_ne.mpr nz,a,Bool.not_true,Bool.or_false,Bool.false_eq_true,
      ↓reduceIte,t,bne_self_eq_false] at ok
    exact r.leaf (fun j p => sup _ (incl p)) ok
  | succ n ih =>
    have nz := r.missing h sub (by omega)
    rw [Grid.search] at ok
    simp only [beq_eq_false_iff_ne.mpr nz,Bool.false_eq_true,↓reduceIte] at ok
    split at ok
    · contradiction
    rename_i nz'
    have v := r.choose (k := n+2) h sub nd (by omega) (fun _ a => r.open_iff h sub a) active (ne_of_beq_false
      (Bool.eq_false_iff.mpr nz'))
    let R (i) := ∃ c ∈ T, c ∉ L ∧ g.slot c = i
    let todo := (g.query L (g.uncovered L) opts stream (n+2)).1
    apply visit_ok (P := fun i => R i ∧ todo.testBit i) (R := R) _ (fun _ => And.left) (fun _ => And.right) _ ok
    · rintro _ ⟨c,m,u,rfl⟩
      exact active c m u
    · obtain ⟨c,m,u,x⟩ := v
      exact ⟨_,⟨c,m,u,rfl⟩,x⟩
    · rintro _ o s ⟨c,m,u,rfl⟩ y rd
      rw [(r.index (h.valid _ m)).2] at y
      apply ih (L := c :: L) (opts := o &&& g.allowedWith (g.slot c)) (stream := s)
        (by rw [List.length_cons]; omega) (List.cons_subset.mpr ⟨m,sub⟩)
        (List.nodup_cons.mpr ⟨u,nd⟩) _ y
      intro d p q
      simp only [List.mem_cons,not_or] at q
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨rd _ ⟨d,p,q.2,rfl⟩,r.together h m p (Ne.symm q.1)⟩

theorem solve {L : List Nat} {stream B F A n} (sup : ∀ c ∈ T, Supplied g.d B F A c)
    (len : L.length + n + 1 = T.length) (sub : L ⊆ T) (nd : L.Nodup)
    (ok : g.check n L stream) : Prove F A cost := by
  apply r.exhaustive h (opts := g.allowed L) (stream := stream) sup len sub nd
  · intro c m u
    clear len nd ok
    induction L with
    | nil =>
      change (2^g.size-1 : Nat).testBit (g.slot c) = true
      rw [Nat.testBit_two_pow_sub_one,decide_eq_true (r.index (h.valid _ m)).1]
    | cons d L ih =>
      simp only [List.mem_cons,not_or] at u
      obtain ⟨ne,w⟩ := u
      obtain ⟨p,q⟩ := List.cons_subset.mp sub
      change (g.allowed L &&& g.allowedWith (g.slot d)).testBit _ = true
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨ih q w,r.together h p m (Ne.symm ne)⟩
  · exact (eq_of_beq ok) ▸ (by decide : (1 : Nat) ≠ 0)

end Verified
end Beavers.Small.Cover
