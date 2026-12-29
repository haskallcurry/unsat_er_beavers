import Beavers.FourDrop
import Beavers.WideSix

/-! A recurrence on the exact dimensions of a minimal unsatisfiable
problem. Keep both an exact-size bound and a bound for arbitrary
subproblems. After saturation, a restriction is minimal. When fewer
clauses disappear than the degree of any other variable, all the other
variables remain active as well. -/
namespace Beavers.Small

def CoreCost (n m k : Nat) : Prop :=
  ∀ {F A L}, Core F A L → L.length = n → F.length = m → Prove F A k

namespace CoreStep

/-- Each row gives two upper bounds. The second also covers smaller
formulas, including ones where some variables have disappeared. -/
structure Row where
  exactSize : Nat → Nat
  budget : Nat → Nat

structure Sound (p : Row) (n m : Nat) : Prop where
  exactSize : ∀ i, i ≤ m → CoreCost n i (p.exactSize i)
  budget : ∀ i, i ≤ m → Solves n i (p.budget i)

def child (p : Row) (m i : Nat) :=
  if i ≤ 3 then p.exactSize (m-i) else p.budget (m-i)

def cost (p q : Row) (m i : Nat) :=
  if i = 4 then max (p.exactSize (m-4)) (q.exactSize (m-4)) else child p m i

def wideChild (p q : Row) (m i j : Nat) :=
  if m-i = 6 ∧ j ≤ 3 then min 6 (cost p q m i) else cost p q m i

def afterUnit (q : Row) (m i : Nat) := child q (m-1) i + 1

/-- A singular elimination or a split on a literal in the main clause.
The latter occurs at least once more than the high sign of the
singular variable. -/
def rare (p : Row) (m t : Nat) :=
  min (p.exactSize (m-1) + t) (p.budget (m-t-1) + p.budget (m-2) + 1)

/-- Drop a sign with two occurrences in a binary. If the second
sign in the binary has two occurrences as well, just one survives.
The opposite sign of the latter loses at least one occurrence. -/
def lowSide (p q : Row) (m j : Nat) :=
  min (child p m 2) (q.exactSize (m-3) + (j-1))

/-- Shortening one companion can make one input redundant. -/
def previous (p : Row) (m : Nat) := max (p.exactSize (m-1)) (p.exactSize (m-2))

def highCost (p q : Row) (m i j : Nat) :=
  let branch := cost p q m i + min (cost p q m j) (afterUnit q m j) + 1
  if j = 2 then min branch (previous p m + i + 1) else branch

/-- The three alternatives in the full case are a binary clause,
a high-degree variable when every clause is wide, and a regular
formula with every literal occurring exactly twice. -/
def Check (n m k : Nat) (p q third : Row) : Prop :=
  2 ≤ n ∧ (4 ≤ m ∧ q.budget (m-3) + 3 ≤ k) ∧
  p.exactSize (m-1) + 2 ≤ k ∧
  (∀ t ∈ List.range (m+1), 3 ≤ t → rare p m t ≤ k) ∧
  min (2 * q.exactSize (m-3) + 3) (previous p m + 3) ≤ k ∧
  (3*m ≤ 4*n → min (2 * q.exactSize (m-3) + 5) (2 * third.exactSize (m-4) + 9) ≤ k) ∧
  ∀ i ∈ List.range (m+1), ∀ j ∈ List.range (m+1),
    2 ≤ i → 2 ≤ j → i+j ≤ m → 5 ≤ i+j →
    ((3 ≤ i → highCost p q m i j ≤ k) ∧
      (i = 2 → lowSide p q m j + min (cost p q m j) (afterUnit q m j) + 1 ≤ k) ∧
      (3*m ≤ (i+j)*n → wideChild p q m i j + wideChild p q m j i + 1 ≤ k))

set_option synthInstance.maxSize 512 in
instance (n m k p q third) : Decidable (Check n m k p q third) := by unfold Check; infer_instance

open Classical

variable {F A L n m k p q third}

theorem unit {r} (s : Core F A L) (u : HasUnit F A) (dim : L.length = n)
    (len : F.length = m) (ih : CoreCost (n-1) (m-1) r) : Prove F A (r+1) := by
  by_cases closed : ∃ C ∈ F, Below C A
  · obtain ⟨C,c,t⟩ := closed; exact Prove.leaf c t
  obtain ⟨C,c,_,l,t⟩ := u
  have p : C l := byContradiction fun no =>
    closed ⟨C,c,fun j v => (t j v).resolve_left (by rintro rfl; contradiction)⟩
  have a : l.1 ∈ L := (s.scope C c _ p).resolve_left fun b =>
    closed ⟨C,c,fun j v => (t j v).elim (fun e => e.symm ▸ b) id⟩
  have := s.unit_once a c t
  have := freq_add F l
  exact split (k := 0) (Prove.leaf c t)
    (in_larger (ih (s.unit_step a c p t) (by rw [List.length_erase_of_mem a,dim])
      (by omega)) drop_sub) (by omega)

theorem degree_le (s : Core F A L) (l : Lit) :
    freq F l + freq F (flip l) ≤ F.length := by
  have aux (G : CNF) (live : ∀ C ∈ G, Live A C) :
      freq G l + freq G (flip l) ≤ G.length := by
    induction G with
    | nil => simp [freq]
    | cons C G ih =>
      have t := ih (fun D d => live D (List.mem_cons_of_mem _ d))
      have h := (live C List.mem_cons_self).opposite (l := l)
      by_cases a : C l <;> by_cases b : C (flip l) <;> simp [freq,a,b] at t h ⊢ <;> omega
  exact aux _ s.live

structure FullInput (F A L n m) : Prop where
  core : Core F A L
  sat : Saturated F A L
  dim : L.length = n
  len : F.length = m
  full : Full F L
  no : ¬ HasUnit F A

def Children (F A) (L : List Nat) (p q m) :=
  ∀ l : Lit, l.1 ∈ L → Prove F (add (flip l) A) (cost p q m (freq F l))

namespace FullInput
variable (h : FullInput F A L n m)
include h

theorem restrict {l} (a : l.1 ∈ L) (few : freq F l ≤ 3) :
    Core (dropLit F l) (add (flip l) A) (L.erase l.1) := by
  apply h.core.restrict h.sat a
  intro i b _
  have := h.full (i,true) b
  have := h.full (i,false) b
  unfold degree; omega

theorem solveChild {l} (a : l.1 ∈ L) (ih : Sound p (n-1) m) :
    Prove F (add (flip l) A) (child p m (freq F l)) := by
  have e : (L.erase l.1).length = n-1 := by rw [List.length_erase_of_mem a,h.dim]
  have := h.len
  have := freq_add F l
  unfold child
  split
  · exact in_larger (ih.exactSize _ (by omega) (h.restrict a (by assumption)) e (by omega)) drop_sub
  · exact ih.budget _ (by omega) (h.core.toProblem.set a) drop_sub e (by omega)

theorem children (hp : Sound p (n-1) m) (hq : Sound q (n-2) m)
    (ok : Check n m k p q third) (hard : ¬ Prove F A k) : Children F A L p q m := by
  intro l a
  have := h.len
  have := freq_add F l
  unfold cost
  split
  · rename_i four
    have ih : Solves (n-2) (m-3) (q.budget (m-3)) := hq.budget (m-3) (by omega)
    rw [← h.dim,← h.len] at ih
    rcases h.core.four_project h.sat a h.full four ih with t | ⟨K,s,e⟩
    · rw [h.len] at t
      exact False.elim (hard (t.mono ok.2.1.2))
    rw [h.dim] at e
    apply in_larger (G := dropLit F l) _ drop_sub
    rcases e with e | e
    · exact (hp.exactSize (m-4) (by omega) s e (by omega)).mono (Nat.le_max_left ..)
    exact (hq.exactSize (m-4) (by omega) s e (by omega)).mono (Nat.le_max_right ..)
  exact h.solveChild a hp

theorem binaryUnit {C l j} (b : Nine.Binary F A L C l j) (ih : Sound q (n-2) m) :
    Prove F (add l A) (afterUnit q m (freq F (flip l))) := by
  have e : (L.erase l.1).length = n-1 := by rw [List.length_erase_of_mem b.a,h.dim]
  have := h.len
  have := freq_add F (flip l)
  have c := in_drop.mpr (show C ∈ F ∧ ¬ C (flip l) from ⟨b.mem,(h.core.live C b.mem).opposite b.p⟩)
  unfold afterUnit child
  rw [show m-1-freq F (flip l) = m-freq F (flip l)-1 by omega]
  split
  · have s := h.restrict (l := flip l) b.a (by assumption)
    rw [flip_flip] at s
    have u : HasUnit (dropLit F (flip l)) (add l A) := ⟨C,c,s.live C c,j,b.sub⟩
    exact in_larger (unit s u e (show (dropLit F (flip l)).length = m-freq F (flip l) by omega)
      (ih.exactSize _ (by omega))) drop_sub
  · obtain ⟨v,_,x⟩ := h.core.live C b.mem
    have := shrink_vars (lit_mem b.a b.p) h.core.nd
    have := b.width
    exact unit_bound (m := m-freq F (flip l)) (h.core.toProblem.unset b.a) drop_sub
      c v x (by omega) (by omega) (by rw [e]; exact ih.budget _ (by omega))

theorem forced {C l j} (b : Nine.Binary F A L C l j) (ch : Children F A L p q m)
    (hq : Sound q (n-2) m) : Prove F (add l A)
      (min (cost p q m (freq F (flip l))) (afterUnit q m (freq F (flip l)))) := by
  by_cases le : cost p q m (freq F (flip l)) ≤ afterUnit q m (freq F (flip l))
  · rw [Nat.min_eq_left le]
    have x := ch (flip l) b.a
    rwa [flip_flip] at x
  rw [Nat.min_eq_right (by omega)]
  exact h.binaryUnit b hq

theorem eliminate {C l j} (b : Nine.Binary F A L C l j) (hp : Sound p (n-1) m)
    (two : freq F (flip l) = 2) : Prove F A (previous p m + freq F l + 1) := by
  apply b.rev.eliminate h.core h.sat h.full two
  intro G g lo hi
  have := h.len
  have d : (L.erase l.1).length = n-1 := by rw [List.length_erase_of_mem b.a,h.dim]
  by_cases eq : G.length = m-1
  · exact (hp.exactSize (m-1) (by omega) g d eq).mono (Nat.le_max_left ..)
  exact (hp.exactSize (m-2) (by omega) g d (by omega)).mono (Nat.le_max_right ..)

theorem binaryHigh {C l j} (b : Nine.Binary F A L C l j)
    (high : 3 ≤ freq F l) (ch : Children F A L p q m) (hp : Sound p (n-1) m)
    (hq : Sound q (n-2) m) (ok : Check n m k p q third) : Prove F A k := by
  have := h.len
  have sum := degree_le h.core l
  have two := h.full (flip l) b.a
  have cost := (ok.2.2.2.2.2.2 (freq F l) (List.mem_range.mpr (by omega))
    (freq F (flip l)) (List.mem_range.mpr (by omega))
    (h.full _ b.a) two (by omega) (by omega)).1 high
  by_cases e : freq F (flip l) = 2 ∧ previous p m + freq F l + 1 ≤ k
  · exact (h.eliminate b hp e.1).mono e.2
  dsimp only [highCost] at cost
  split at cost <;> exact split (h.forced b ch hq) (ch l b.a) (by omega)

theorem low {C l j} (b : Nine.Binary F A L C l j) (x : freq F l = 2)
    (y : freq F j = 2) (hq : Sound q (n-2) m) :
    Prove F (add (flip l) A) (q.exactSize (m-3) + (freq F (flip j)-1)) := by
  have z := h.restrict b.a (show freq F l ≤ 3 by omega)
  have a := (List.mem_erase_of_ne b.ne).mpr b.b
  have one : freq (dropLit F l) j = 1 := by
    have := freq_decrease b.mem b.p b.q
    have := occurs_iff.mp (z.occurs (l := j) a)
    omega
  have := h.len
  have := freq_add F l
  have := h.core.binary_loss h.sat b.b b.mem b.q b.sub
  have r := z.elim_cost (l := flip j) (k := q.exactSize (m-3)) a (by rwa [flip_flip]) (by
    intro G g e
    exact hq.exactSize _ (by omega) g
      (by simp only [flip,List.length_erase_of_mem a,List.length_erase_of_mem b.a,h.dim]; omega)
      (by omega))
  exact in_larger (r.mono (by omega)) drop_sub

/-- Order the endpoints so the larger opposite frequency pays
for the forced branch and bounds the singular elimination. -/
theorem binaryLow {C l j} (b : Nine.Binary F A L C l j)
    (x : freq F l = 2) (y : freq F j = 2) (le : freq F (flip j) ≤ freq F (flip l))
    (ch : Children F A L p q m) (hp : Sound p (n-1) m) (hq : Sound q (n-2) m) (ok : Check n m k p q third) :
    Prove F A k := by
  have := h.len
  have sum := degree_le h.core l
  have two := h.full (flip j) b.b
  have r := h.low b x y hq
  by_cases high : 3 ≤ freq F (flip l)
  · have cost := (ok.2.2.2.2.2.2 2 (List.mem_range.mpr (by omega))
      (freq F (flip l)) (List.mem_range.mpr (by omega))
      (by decide) (h.full _ b.a) (by omega) (by omega)).2.1 rfl
    have side : Prove F (add (flip l) A) (lowSide p q m (freq F (flip l))) := by
      unfold lowSide
      have v := h.solveChild b.a hp
      rw [x] at v
      by_cases a : child p m 2 ≤ q.exactSize (m-3) + (freq F (flip l)-1)
      · rwa [Nat.min_eq_left a]
      rw [Nat.min_eq_right (by omega)]
      exact r.mono (by omega)
    exact split (h.forced b ch hq) side (by omega)
  have lim := ok.2.2.2.2.1
  by_cases short : previous p m + 3 ≤ k
  · exact (h.eliminate b hp (by omega)).mono (by omega)
  have u := h.binaryUnit b hq
  rw [show freq F (flip l) = 2 by omega] at u
  change Prove F (add l A) (q.exactSize (m-3)+1) at u
  exact split u r (by omega)

theorem binary {C l j} (b : Nine.Binary F A L C l j)
    (ch : Children F A L p q m) (hp : Sound p (n-1) m) (hq : Sound q (n-2) m) (ok : Check n m k p q third) :
    Prove F A k := by
  by_cases high : 3 ≤ freq F l
  · exact h.binaryHigh b high ch hp hq ok
  by_cases other : 3 ≤ freq F j
  · exact h.binaryHigh b.rev other ch hp hq ok
  have := h.full l b.a
  have := h.full j b.b
  by_cases le : freq F (flip j) ≤ freq F (flip l)
  · exact h.binaryLow b (by omega) (by omega) le ch hp hq ok
  exact h.binaryLow b.rev (by omega) (by omega) (by omega) ch hp hq ok

theorem regular (each : ∀ l : Lit, l.1 ∈ L → freq F l = 2)
    (hq : Sound q (n-2) m) (pos : 0 < L.length) :
    Prove F A (2 * q.exactSize (m-3) + 5) := by
  have reg : Regular F A := by
    rintro l f ⟨C,c,u⟩
    have a := (h.core.scope C c l u).resolve_left f.1
    exact ⟨each _ a,each _ a⟩
  have cost (l : Lit) (a : l.1 ∈ L) :
      Prove F (add (flip l) A) (q.exactSize (m-3)+2) := by
    have s := h.restrict (l := l) a (by rw [each l a]; decide)
    obtain ⟨j,f,⟨C,c,t⟩,thin,few⟩ := reg.child (l := l) h.no h.core.live
      ⟨h.core.free _ a _,h.core.free _ a _⟩ (h.core.occurs (l := l) a)
    have b := (s.scope C c _ t).resolve_left f.1
    obtain ⟨D,d,u⟩ := s.occurs (l := flip j) b
    have one : freq (dropLit F l) (flip j) = 1 := by
      have := occurs_iff.mp (s.occurs (l := flip j) b)
      have := one_of_unique (C := D) (l := flip j) s.nodup
        (fun E e v => byContradiction fun ne => thin ⟨E,e,D,d,ne,v,u⟩)
      omega
    have := h.len
    have := each l a
    have := freq_add F l
    have z := s.elim_cost (k := q.exactSize (m-3)) b one (by
      intro G g e
      exact hq.exactSize _ (by omega) g
        (by rw [List.length_erase_of_mem b,List.length_erase_of_mem a,h.dim]; omega)
        (by omega))
    exact in_larger (z.mono (by omega)) drop_sub
  obtain ⟨i,a⟩ := List.exists_mem_of_length_pos pos
  exact ((cost (i,false) a).split (cost (i,true) a)).mono (by omega)

theorem regularDouble (each : ∀ l : Lit, l.1 ∈ L → freq F l = 2)
    (wide : ∀ C ∈ F, 3 ≤ (vars C L).length)
    (ht : Sound third (n-3) m) (pos : 0 < L.length) :
    Prove F A (2 * third.exactSize (m-4) + 9) := by
  have cost (l : Lit) (a : l.1 ∈ L) :
      Prove F (add (flip l) A) (third.exactSize (m-4)+4) := by
    obtain ⟨C,c,p⟩ := h.core.occurs (l := l) a
    obtain ⟨j,t,b,d,ne,u,v⟩ := h.core.companions (wide _ c) a p
    have e := each l a
    have s := h.restrict (l := l) a (by omega)
    have one {y : Lit} (m : y.1 ∈ L.erase l.1) (w : C y) : freq (dropLit F l) y = 1 := by
      have := freq_decrease c p w
      have := occurs_iff.mp (s.occurs (l := y) m)
      have := each y (List.mem_of_mem_erase m)
      omega
    have few {y : Lit} (m : y.1 ∈ L.erase l.1) : freq (dropLit F l) (flip y) ≤ 2 :=
      Nat.le_trans freq_drop (Nat.le_of_eq (each (flip y) (List.mem_of_mem_erase m)))
    obtain ⟨D,r,w⟩ := s.occurs (l := j) b
    obtain ⟨E,z,f⟩ := s.occurs (l := t) d
    have nd : C ≠ D := fun eq => (in_drop.mp r).2 (eq ▸ p)
    have miss := h.core.separate h.sat (List.mem_of_mem_erase b) (List.mem_of_mem_erase d)
      (Ne.symm ne) c u v (each _ (List.mem_of_mem_erase b)) (each _ (List.mem_of_mem_erase d))
      (drop_sub r) nd w
    have := freq_add F l
    have := h.len
    refine in_larger (G := dropLit F l) ?_ drop_sub
    apply s.two_singles b d ne r z w f miss (one b u) (one d v) (few b) (few d)
    intro G K g dim len
    rw [List.length_erase_of_mem a,h.dim] at dim
    exact ht.exactSize _ (by omega) g (by omega) (by omega)
  obtain ⟨i,a⟩ := List.exists_mem_of_length_pos pos
  exact ((cost (i,false) a).split (cost (i,true) a)).mono (by omega)

theorem solveWide {l} (a : l.1 ∈ L) (w : ∀ C ∈ F, 3 ≤ (vars C L).length)
    (ch : Children F A L p q m) :
    Prove F (add (flip l) A) (wideChild p q m (freq F l) (freq F (flip l))) := by
  have side := ch _ a
  unfold wideChild
  split
  · rename_i e
    by_cases small : 6 ≤ cost p q m (freq F l)
    · rw [Nat.min_eq_left small]
      have := freq_add F l
      have := h.len
      exact h.core.wide_six h.sat w a (by omega) e.2
    rwa [Nat.min_eq_right (by omega)]
  exact side

theorem wide (w : ∀ C ∈ F, 3 ≤ (vars C L).length)
    (ch : Children F A L p q m) (hq : Sound q (n-2) m) (ht : Sound third (n-3) m)
    (ok : Check n m k p q third) :
    Prove F A k := by
  have dim := h.dim
  have len := h.len
  have pos : 0 < L.length := by have := ok.1; omega
  obtain ⟨i,a⟩ := List.exists_mem_of_length_pos pos
  obtain ⟨_,⟨j,b,rfl⟩,top⟩ := exists_max_nat (P := fun t => ∃ j ∈ L, degree F j = t)
    (m := F.length) ⟨_,i,a,rfl⟩ (by
      rintro _ ⟨u,_,rfl⟩
      rw [degree_eq F (u,true)]
      exact degree_le h.core _)
  have lim (u) (x : u ∈ L) : degree F u ≤ degree F j := top _ ⟨_,x,rfl⟩
  have avg := Nat.le_trans (Eight.wide_sum w) (Eight.sum_bound lim)
  rw [dim,len] at avg
  by_cases sm : degree F j ≤ 4
  · have each (l : Lit) (x : l.1 ∈ L) : freq F l = 2 := by
      have u := lim l.1 x
      rw [degree_eq F l] at u
      have := h.full l x
      have := h.full (flip l) x
      omega
    have bound := ok.2.2.2.2.2.1 (Nat.le_trans avg (Nat.mul_le_mul_right _ sm))
    by_cases small : 2 * q.exactSize (m-3) + 5 ≤ k
    · exact (h.regular each hq pos).mono small
    exact (h.regularDouble each w ht pos).mono (by omega)
  have sum := degree_le h.core (j,true)
  change freq F (j,true) + freq F (j,false) ≤ _ at sum
  unfold degree at sm avg
  have cost := (ok.2.2.2.2.2.2 (freq F (j,true)) (List.mem_range.mpr (by omega))
    (freq F (j,false)) (List.mem_range.mpr (by omega))
    (h.full _ b) (h.full _ b) (by omega) (by omega)).2.2 avg
  exact ((h.solveWide (l := (j,false)) b w ch).split
    (h.solveWide (l := (j,true)) b w ch)).mono (by simp only [flip,Bool.not_false,Bool.not_true]; omega)

theorem solve (hp : Sound p (n-1) m) (hq : Sound q (n-2) m) (ht : Sound third (n-3) m)
    (ok : Check n m k p q third) :
    Prove F A k := by
  by_cases done : Prove F A k
  · exact done
  have ch := h.children hp hq ok done
  by_cases has : ∃ C ∈ F, (vars C L).length ≤ 2
  · obtain ⟨C,c,w⟩ := has
    have := h.core.width h.no c
    obtain ⟨i,u⟩ := List.exists_mem_of_length_pos (show 0 < (vars C L).length by omega)
    obtain ⟨a,t⟩ := mem_vars.mp u
    obtain ⟨v,x⟩ : ∃ v, C (i,v) := t.elim (fun p => ⟨true,p⟩) (fun p => ⟨false,p⟩)
    obtain ⟨j,b,ne,y,z⟩ := h.core.binary_other h.no a c x w
    exact h.binary (l := (i,v)) (j := j) (C := C) ⟨c,a,b,ne,x,y,z,w⟩ ch hp hq ok
  exact h.wide (fun C c => Nat.lt_of_not_ge (fun w => has ⟨C,c,w⟩)) ch hq ht ok

end FullInput

theorem solve (hp : Sound p (n-1) m) (hq : Sound q (n-2) m) (ht : Sound third (n-3) m)
    (ok : Check n m k p q third) :
    CoreCost n m k := by
  intro F A L s dim size
  obtain ⟨G,g,sat,e,w⟩ := s.saturate
  have len := e.trans size
  have small := ok.2.2.1
  apply w.prove
  by_cases u : HasUnit G A
  · exact (unit g u dim len (hp.exactSize _ (by omega))).mono (by omega)
  by_cases full : Full G L
  · exact FullInput.solve ⟨g,sat,dim,len,full,u⟩ hp hq ht ok
  obtain ⟨l,j,_,_,a,b,_,_,_,one,two,le,_⟩ := g.singular_pivot sat u full
  have cheap := g.elim_cost (l := flip l) (k := p.exactSize (m-1)) a (by rwa [flip_flip]) (by
    intro T z r
    exact hp.exactSize _ (by omega) z (by simp only [flip,List.length_erase_of_mem a,dim])
      (by omega))
  by_cases enough : p.exactSize (m-1) + freq G (flip l) ≤ k
  · exact cheap.mono enough
  have := freq_add G (flip l)
  have t := ok.2.2.2.1 (freq G (flip l)) (List.mem_range.mpr (by omega)) (by omega)
  unfold rare at t
  rw [degree_eq G l] at le
  have := freq_add G j
  have := freq_add G (flip j)
  have d : (L.erase j.1).length = n-1 := by rw [List.length_erase_of_mem b,dim]
  exact split (hp.budget (m-2) (by omega) (g.toProblem.unset b) drop_sub d (by omega))
    (hp.budget (m-freq G (flip l)-1) (by omega) (g.toProblem.set b) drop_sub d (by omega))
    (by omega)

end CoreStep
end Beavers.Small
