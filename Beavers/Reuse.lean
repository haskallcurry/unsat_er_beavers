import Beavers.Overhead

/-! Trace a resolution DAG backwards from its requested lines. Every
step increases the number of requests by one at most. Every merge
of duplicate requests spends a unit of the difference between this
bound and the number of distinct inputs actually used. -/
namespace Beavers.Reuse
open Classical

def Subadditive (w : Clause → Nat) :=
  ∀ C D i, w (resolve C D i) ≤ w C + w D

def total (w : Clause → Nat) (L : CNF) := (L.map w).sum

@[simp] theorem cons_total (w C L) : total w (C :: L) = w C + total w L := by
  simp [total]

theorem max_sub {w v} (h : Subadditive w) (g : Subadditive v) :
    Subadditive (fun C => max (w C) (v C)) := by
  intro C D i
  have := h C D i
  have := g C D i
  dsimp
  omega

def Transfers (L S : CNF) : Prop := ∀ w, Subadditive w → total w L ≤ total w S

def Shares (L S : CNF) : Prop :=
  ∃ R, ∀ w v, Subadditive w → Subadditive v → v R = 0 →
    w R + total v L ≤ total (fun C => max (w C) (v C)) S

/-- The second weight may also charge for using the shared line.
There are exactly two requests at the unique merge. -/
def PaidShares (L S : CNF) : Prop :=
  ∃ R, ∀ w v, Subadditive w → Subadditive v →
    w R + total v L ≤ total (fun C => max (w C) (v C)) S + 2 * v R

/-- A trace with at most k merges. Each merge can be charged with
a new subadditive weight. The intermediate lists need not be distinct. -/
inductive Layers : CNF → CNF → Nat → Prop
  | transfer {L S k} : Transfers L S → Layers L S k
  | share {L M S k} : PaidShares L M → Layers M S k → Layers L S (k+1)

structure Trace (L S : CNF) (r : Nat) : Prop where
  bound : S.length ≤ L.length + r
  layers : Layers L S (L.length + r - S.length)

variable {L S M : CNF} {r t : Nat}

theorem Layers.zero (a : Layers L S 0) : Transfers L S := by
  cases a with | transfer h => exact h

theorem Layers.more (a : Layers L S r) (le : r ≤ t) : Layers L S t := by
  induction a generalizing t with
  | transfer h => exact .transfer h
  | share h _ ih =>
    cases t with
    | zero => omega
    | succ t => exact .share h (ih (by omega))

theorem Layers.pre (x : Transfers L M) (b : Layers M S t) : Layers L S t := by
  cases b with
  | transfer y => exact .transfer (fun w h => Nat.le_trans (x w h) (y w h))
  | share y z =>
    obtain ⟨R,f⟩ := y
    exact .share ⟨R,fun w v h g => Nat.le_trans (Nat.add_le_add_left (x v g) _) (f w v h g)⟩ z

theorem Layers.trans (a : Layers L M r) (b : Layers M S t) : Layers L S (r+t) := by
  induction a with
  | transfer h => exact (b.pre h).more (by omega)
  | share x _ ih => rw [Nat.succ_add]; exact .share x (ih b)

theorem Layers.cons (a : Layers L S r) (C : Clause) : Layers (C :: L) (C :: S) r := by
  induction a with
  | transfer x =>
    apply Layers.transfer
    intro w h
    simpa using Nat.add_le_add_left (x w h) (w C)
  | share x _ ih =>
    obtain ⟨R,y⟩ := x
    refine .share ⟨R,?_⟩ ih
    intro w v h g
    have := y w v h g
    simp only [cons_total]
    omega

theorem Trace.tight (a : Trace L S r) (e : S.length = L.length+r) : Transfers L S := by
  exact (a.layers.more (t := 0) (by omega)).zero

theorem Trace.paid (a : Trace L S r) (le : L.length+r ≤ S.length+1) :
    Transfers L S ∨ PaidShares L S := by
  cases a.layers.more (t := 1) (by omega) with
  | transfer h => exact .inl h
  | share x y =>
    obtain ⟨R,f⟩ := x
    exact .inr ⟨R,fun w v h g => Nat.le_trans (f w v h g)
      (Nat.add_le_add_right (y.zero _ (max_sub h g)) _)⟩

theorem total_sub (w : Clause → Nat) {T} (nd : S.Nodup) (sub : S ⊆ T) :
    total w S ≤ total w T := by
  induction S generalizing T with
  | nil => exact Nat.zero_le _
  | cons C S ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨m,s⟩ := List.cons_subset.mp sub
    obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp m
    have le := ih nd (T := A ++ B) (by
      intro D d
      have := s d
      have ne : D ≠ C := by rintro rfl; contradiction
      simpa [ne] using this)
    simp only [total,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at le ⊢
    omega

theorem Trace.near (a : Trace L S r) (le : L.length + r ≤ S.length + 1) :
    Transfers L S ∨ Shares L S := by
  rcases a.paid le with h | ⟨R,t⟩
  · exact Or.inl h
  exact Or.inr ⟨R,fun w v h g z => by simpa [z] using t w v h g⟩

theorem Trace.trans (a : Trace L M r) (b : Trace M S t) : Trace L S (r+t) := by
  have := a.bound
  have := b.bound
  exact ⟨by omega,(a.layers.trans b.layers).more (by omega)⟩

private theorem Trace.single (b : S.length ≤ L.length+r) (a : Transfers L S) :
    Trace L S r := ⟨b,.transfer a⟩

private theorem Trace.cons (a : Trace L S 0) (C : Clause) : Trace (C :: L) (C :: S) 0 :=
  ⟨by simpa using a.bound,(a.layers.cons C).more (by simp)⟩

private theorem merge {C} (m : C ∈ S) : Trace (C :: S) S 0 := by
  refine ⟨by simp,?_⟩
  rw [List.length_cons,Nat.add_zero,show S.length+1-S.length = 1 by omega]
  refine .share ⟨C,?_⟩ (.transfer (fun _ _ => Nat.le_refl _))
  intro w v _ _
  obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp m
  have le (T : CNF) : total v T ≤ total (fun D => max (w D) (v D)) T := by
    induction T with
    | nil => exact Nat.le_refl _
    | cons D T ih => simp only [cons_total]; omega
  have := le A
  have := le B
  simp only [total,List.map_cons,List.map_append,List.sum_append,List.sum_cons] at *
  omega

/-- Collapse duplicate requests and account for each merge. -/
private theorem unique (L : CNF) :
    ∃ S, S.Nodup ∧ S ⊆ L ∧ L ⊆ S ∧ Trace L S 0 := by
  induction L with
  | nil => exact ⟨[],by simp,by simp,by simp,Trace.single (by simp) (fun _ _ => Nat.le_refl _)⟩
  | cons C L ih =>
    obtain ⟨S,nd,u,v,a⟩ := ih
    by_cases m : C ∈ S
    · exact ⟨S,nd,List.subset_cons_of_subset _ u,List.cons_subset.mpr ⟨m,v⟩,
        (a.cons C).trans (merge m)⟩
    exact ⟨C :: S,List.nodup_cons.mpr ⟨m,nd⟩,List.cons_subset_cons _ u,
      List.cons_subset_cons _ v,a.cons C⟩

private theorem erase_total {C} (m : C ∈ L) (w) :
    total w L = w C + total w (L.erase C) := by
  induction L with
  | nil => contradiction
  | cons D L ih =>
    by_cases e : D = C
    · subst D; simp
    rw [List.erase_cons_tail (by simp [e]),cons_total,cons_total,ih ((List.mem_cons.mp m).resolve_left (Ne.symm e))]
    omega

theorem trace {F G} (d : Derive F G r 0) (L : CNF) (nd : L.Nodup) (sub : L ⊆ G) :
    ∃ S : CNF, S.Nodup ∧ S ⊆ F ∧ Trace L S r ∧
      ∃ J t, Derive S J t 0 ∧ L ⊆ J ∧ t ≤ r := by
  generalize he : 0 = e at d
  induction d generalizing L with
  | start =>
    exact ⟨L,nd,sub,Trace.single (by simp) (fun _ _ => Nat.le_refl _),
      L,0,.start,List.Subset.refl _,Nat.le_refl _⟩
  | ext => contradiction
  | @res H r _ C D i prev c d p q ih =>
    let R := resolve C D i
    by_cases use : R ∈ L
    · let A := C :: D :: L.erase R
      have m : L.erase R ⊆ H := by
        intro X x
        obtain ⟨n,u⟩ := nd.mem_erase_iff.mp x
        exact (List.mem_cons.mp (sub u)).resolve_left n
      have one : Trace L A 1 := by
        apply Trace.single
        · have := List.length_erase_of_mem use
          have := List.length_pos_of_mem use
          simp only [A,List.length_cons]; omega
        intro w h
        rw [erase_total use]
        have t : w R ≤ w C + w D := h C D i
        simp only [A,cons_total]; omega
      obtain ⟨M,ok,x,y,zero⟩ := unique A
      obtain ⟨S,n,v,z,J,t,f,w,l⟩ := ih M ok
        (List.Subset.trans x (by simp [A,List.cons_subset,c,d,m])) he
      have a : A ⊆ J := List.Subset.trans y w
      obtain ⟨b,u⟩ := List.cons_subset.mp a
      obtain ⟨g,j⟩ := List.cons_subset.mp u
      refine ⟨S,n,v,?_,_,_,f.res b g p q,List.Subset.trans
        (List.perm_cons_erase use).subset (List.cons_subset_cons _ j),by omega⟩
      simpa only [Nat.add_zero,Nat.add_comm 1] using ((one.trans zero).trans z)
    · obtain ⟨S,n,v,z,J,t,f,w,l⟩ := ih L nd (fun _ a =>
        (List.mem_cons.mp (sub a)).resolve_left (by rintro rfl; contradiction)) he
      have := z.bound
      exact ⟨S,n,v,⟨by omega,z.layers.more (by omega)⟩,
        J,t,f,w,by omega⟩

end Beavers.Reuse
