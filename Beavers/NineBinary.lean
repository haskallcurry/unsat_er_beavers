import Beavers.NineDegree

/-! Any binary in a five-variable counterexample must use two signs of
frequency two, both with opposite frequency three. Each sign must have
a companion clause on at least four variables. -/
namespace Beavers.Small.Nine
open Classical FourSeven

structure Binary (F : CNF) (A : Clause) (L : List Nat) (C : Clause) (l k : Lit) : Prop where
  mem : C ∈ F
  a : l.1 ∈ L
  b : k.1 ∈ L
  ne : k.1 ≠ l.1
  p : C l
  q : C k
  sub : Below C (add k (add l A))
  width : (vars C L).length ≤ 2

variable {F A L C l k} (e : Binary F A L C l k) (h : Bad F A L)

theorem Binary.rev (z : Binary F A L C l k) : Binary F A L C k l :=
  ⟨z.mem,z.b,z.a,Ne.symm z.ne,z.q,z.p,z.sub.swap,z.width⟩

theorem Bad.toBinary {l C} (h : Bad F A L) (a : l.1 ∈ L) (c : C ∈ F) (p : C l)
    (w : (vars C L).length ≤ 2) : ∃ k, Binary F A L C l k := by
  obtain ⟨k,b,ne,q,t⟩ := h.core.binary_other h.unit a c p w
  exact ⟨k,c,a,b,ne,p,q,t,w⟩

include e h

theorem Binary.low : freq F l = 2 := by
  have le := h.limit e.a
  have lo := h.full l e.a
  by_cases high : 3 ≤ freq F l
  · have u := h.binary_unit e.a e.mem e.p e.width (h.full _ e.a)
    have hard : ¬ Prove F (add (flip l) A) 6 := fun p => h.hard (split u p (by decide))
    have := freq_add F l
    have := h.len
    have eq : freq F l = 3 := by
      by_cases four : freq F l = 4
      · exact False.elim (hard ((by_clauses 5 (h.core.toProblem.set e.a).toState drop_sub
          (by omega)).mono (by decide)))
      omega
    have g := h.six e.a eq hard
    have m := (List.mem_erase_of_ne e.ne).mpr e.b
    have := g.regular k m
    have := g.regular (flip k) m
    have := freq_decrease e.mem e.p e.q
    have := h.core.binary_loss h.sat e.b e.mem e.q e.sub
    have deg := h.degree k.1 e.b
    rw [degree_eq F k] at deg
    omega
  omega

/-- After setting l true, k is singular. Its other polarity loses at
least one occurrence in the companion of the binary. -/
theorem Binary.elim : Prove F (add (flip l) A) (5 + (freq F (flip k) - 1)) := by
  have lo := e.low h
  have low := e.rev.low h
  have g := h.child e.a (by omega)
  have m := (List.mem_erase_of_ne e.ne).mpr e.b
  have one : freq (dropLit F l) k = 1 := by
    have := freq_decrease e.mem e.p e.q
    have := occurs_iff.mp (g.occurs (l := k) m)
    omega
  have := freq_add F l
  have := h.len
  have := h.core.binary_loss h.sat e.b e.mem e.q e.sub
  have t := g.elim_cost (l := flip k) (k := 5) m (by rwa [flip_flip]) (by
    intro T z r
    have len : ((L.erase l.1).erase (flip k).1).length = 3 := by
      rw [show (flip k).1 = k.1 from rfl,List.length_erase_of_mem m,
        List.length_erase_of_mem e.a,h.dim]
    exact three_six z.toProblem (List.Subset.refl _) len (by omega))
  exact in_larger (t.mono (by omega)) drop_sub

theorem Binary.high : freq F (flip l) = 3 := by
  have lo := h.full (flip l) e.a
  have le := h.limit (l := flip l) e.a
  by_cases two : freq F (flip l) = 2
  · have t := e.rev.elim h
    rw [two] at t
    exact False.elim (h.hard (split (h.binary_unit e.b e.mem e.q e.width (h.full _ e.b))
      t (by decide)))
  by_cases four : freq F (flip l) = 4
  · have := freq_add F (flip l)
    have := h.len
    obtain ⟨v,_,x⟩ := h.core.live C e.mem
    have := shrink_vars (lit_mem e.a e.p) h.core.nd
    have := e.width
    have t := unit_bound (m := 5) (k := 3) (h.core.toProblem.unset e.a) drop_sub
      (in_drop.mpr ⟨e.mem,(h.core.live C e.mem).opposite e.p⟩) v x (by omega) (by omega)
      (by intro G B K H g sub _ len; exact by_clauses 4 g.toState sub len)
    exact False.elim (h.hard (split t (h.seven e.a (h.full _ e.a)) (by decide)))
  omega

/-- A companion of width at most three would become a unit after
falsifying l and satisfying k. This shortens the other side too. -/
theorem Binary.long {D} (d : D ∈ F) (p : D l) (ne : C ≠ D) : 4 ≤ (vars D L).length := by
  apply Nat.le_of_not_gt
  intro small
  have q := h.core.companion h.sat e.b e.mem d ne e.q e.sub p
  have v := h.core.live D d
  have m := (List.mem_erase_of_ne e.ne).mpr e.b
  have t := h.core.toProblem.unset e.a
  have g := t.set m
  have x : D ∈ dropLit (dropLit F (flip l)) k := in_drop.mpr
    ⟨in_drop.mpr ⟨d,v.opposite p⟩,fun r => v.opposite r q⟩
  have := shrink_vars (lit_mem e.a p) h.core.nd
  have z := shrink_vars (lit_mem (l := flip k) m q) (h.core.nd.erase _)
  rw [show (flip k).1 = k.1 from rfl] at z
  have := h.len
  have := e.high h
  have := freq_add F (flip l)
  have := drop_one (in_drop.mpr ⟨e.mem,(h.core.live C e.mem).opposite e.p⟩) e.q
  obtain ⟨u,_,bad⟩ := v
  have sub : dropLit (dropLit F (flip l)) k ⊆ F := List.Subset.trans drop_sub drop_sub
  have cost := unit_bound (m := 5) (k := 3) g sub x u bad
    (by change (vars D ((L.erase l.1).erase k.1)).length ≤ _; omega) (by omega)
    (by intro G B K H s w _ len; exact by_clauses 4 s.toState w len)
  have a : Prove F (add l A) 5 := split (k := 0) (Prove.leaf e.mem e.sub) cost (by decide)
  have b := e.elim h
  rw [e.rev.high h] at b
  exact h.hard (split a b (by decide))

theorem Binary.next :
    ∃ D ∈ F, C ≠ D ∧ D l ∧ D (flip k) ∧ 4 ≤ (vars D L).length := by
  obtain ⟨D,d,p,ne⟩ := h.core.second (h.full l e.a) C
  exact ⟨D,d,ne,p,h.core.companion h.sat e.b e.mem d ne e.q e.sub p,e.long h d p ne⟩

theorem Binary.charge : mass F L l.1 ≤ 11 := by
  have x : freq (binaries F L) l ≤ 1 :=
    one_of_unique (C := C) (h.core.nodup.sublist List.filter_sublist) (by
      intro D d p
      obtain ⟨a,w⟩ := List.mem_filter.mp d
      have := of_decide_eq_true w
      exact byContradiction fun n => by have := e.long h a p (Ne.symm n); omega)
  have y : freq (binaries F L) (flip l) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨D,d,p⟩ := occurs_iff.mpr pos
    obtain ⟨a,w⟩ := List.mem_filter.mp d
    obtain ⟨_,u⟩ := h.toBinary (l := flip l) e.a a p (of_decide_eq_true w)
    have := e.high h
    have := u.low h
    omega
  have := e.low h
  have := e.high h
  obtain ⟨i,r⟩ := l
  cases r <;> simp only [mass,flip,Bool.not_true,Bool.not_false] at * <;> omega

omit e

theorem Bad.charge (i) (a : i ∈ L) : mass F L i ≤ 12 ∧
    (12 ≤ mass F L i → Small.degree F i = 6) := by
  have t (b : Bool) (x : 0 < freq (binaries F L) (i,b)) : mass F L i ≤ 11 := by
    obtain ⟨C,c,p⟩ := occurs_iff.mpr x
    obtain ⟨d,w⟩ := List.mem_filter.mp c
    obtain ⟨_,u⟩ := h.toBinary a d p (of_decide_eq_true w)
    exact u.charge h
  have := t true
  have := t false
  have := h.degree i a
  unfold mass Small.degree at *
  omega

end Beavers.Small.Nine
