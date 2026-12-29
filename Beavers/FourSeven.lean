import Beavers.Eliminate

/-! On four variables seven clauses suffice for at most eight resolutions.
A harder input would have too few incidences to support all seven clauses,
even after accounting for the possibility of binary clauses. -/
namespace Beavers.Small
open Classical

theorem three_six : Solves 3 6 5 := by
  intro F A L H s sub e len
  apply s.pull sub
  obtain ⟨b,u⟩ := s.renumber
  rw [e] at b
  exact Near.two_of_length b u (by simp; omega)

theorem one_any (m) : Solves 1 m 1 := by
  intro F A L H s sub e len
  apply s.pull sub
  obtain ⟨b,u⟩ := s.renumber
  rw [e] at b
  exact tree u (Frame.start b (fun _ => false))

namespace FourSeven

/-- A three-variable problem requiring four steps can have only one
unit occurrence. On satisfying a unit, any remaining unit would leave
at most one free variable. -/
private theorem unique_unit {F A H L} (s : Problem F A L) (sub : F ⊆ H)
    (len : F.length ≤ 5) (e : L.length = 3) (hard : ¬ Prove H A 3)
    {C} (c : C ∈ F) (v : Live A C) (w : (vars C L).length ≤ 1) :
    ∃ k, freq F k ≤ 1 ∧ ∀ D ∈ F, Live A D → (vars D L).length ≤ 1 → D k := by
  have no : ∀ D ∈ F, ¬ Below D A := fun _ h b => hard (Prove.leaf (sub h) b)
  obtain ⟨k,p,b,lt⟩ := unit_step s.toState no c v (short_one s c v w)
  have kp : C k := byContradiction fun n =>
    no C c (fun j t => (p j t).resolve_left (by rintro rfl; contradiction))
  have kn : ¬ A k := fun n => no C c (fun j t => (p j t).elim (fun h => h.symm ▸ n) id)
  have km := (s.scope C c k kp).resolve_left kn
  have rest : ¬ Prove H (add (flip k) A) 2 :=
    fun h => hard (split (k := 0) (Prove.leaf (sub c) p) h (by decide))
  have gh := List.Subset.trans (drop_sub (l := k)) sub
  refine ⟨k,?_,?_⟩
  · have := freq_add F k
    exact Nat.le_of_not_gt fun h => rest (by_clauses 3 b gh (by omega))
  intro D d live width
  apply byContradiction
  intro q
  obtain ⟨a,_,t⟩ := live
  have short : (vars D (L.erase k.1)).length ≤ 1 :=
    Nat.le_trans (List.erase_sublist.filter _).length_le width
  apply rest
  apply unit_bound (m := 4) (k := 1) (s.set km) gh (in_drop.mpr ⟨d,q⟩) a t short (by omega)
  rw [List.length_erase_of_mem km,e]
  exact one_any _

noncomputable def binaries (F : CNF) (L : List Nat) :=
  F.filter fun C => decide ((vars C L).length ≤ 2)

private theorem binary_le {F L l k}
    (rel : ∀ D ∈ F, D l → (vars D L).length ≤ 2 → ¬ D (flip l) ∧ D k) :
    freq (binaries F L) l ≤ freq (dropLit F (flip l)) k := by
  induction F with
  | nil => simp [freq,binaries,dropLit]
  | cons D F ih =>
    have step := ih (fun X x => rel X (List.mem_cons_of_mem _ x))
    have r := rel D List.mem_cons_self
    simp only [freq,binaries,dropLit,List.filter_filter] at step ⊢
    simp only [List.filter_cons]
    split <;> split <;> simp_all <;> omega

private theorem small {F A L l} (s : Problem F A L) (live : ∀ C ∈ F, Live A C)
    (a : l.1 ∈ L) (D) (d : D ∈ F) (q : D l) (b : (vars D L).length ≤ 2) :
      D ∈ dropLit F (flip l) ∧ Live (add l A) D ∧ (vars D (L.erase l.1)).length ≤ 1 := by
    have v := live D d
    have r : Live (add l A) D := by
      obtain ⟨v,u,g⟩ := v
      refine ⟨v,?_,g⟩
      rintro ⟨j,rfl | t,h⟩
      · exact g ⟨_,q,h⟩
      · exact u ⟨_,t,h⟩
    have m : l.1 ∈ vars D L := by
      refine mem_vars.mpr ⟨a,?_⟩
      obtain ⟨i,t⟩ := l
      cases t <;> simp [q]
    have := shrink_vars m s.nd
    exact ⟨in_drop.mpr ⟨d,v.opposite q⟩,r,by omega⟩

private theorem few_binary {F A H L l} (s : Problem F A L) (sub : F ⊆ H)
    (live : ∀ C ∈ F, Live A C) (a : l.1 ∈ L) (len : (dropLit F (flip l)).length ≤ 5)
    (e : L.length = 4) (hard : ¬ Prove H (add l A) 3)
    {C} (c : C ∈ F) (p : C l) (w : (vars C L).length ≤ 2) :
    freq (binaries F L) l ≤ 1 := by
  have z := s.unset a
  have small := small s live a
  obtain ⟨x,y,t⟩ := small C c p w
  obtain ⟨k,le,h⟩ := unique_unit z (List.Subset.trans drop_sub sub) len
    (by rw [List.length_erase_of_mem a,e]) hard x y t
  apply Nat.le_trans _ le
  have rel (D) (d : D ∈ F) (q : D l) (b : (vars D L).length ≤ 2) :
      ¬ D (flip l) ∧ D k := by
    obtain ⟨m,v,j⟩ := small D d q b
    exact ⟨(in_drop.mp m).2,h D m v j⟩
  exact binary_le rel

private structure Hard (F A L H) : Prop where
  s : Problem F A L
  sub : F ⊆ H
  live : ∀ C ∈ F, Live A C
  len : F.length = 7
  dim : L.length = 4
  hard : ¬ Prove H A 8

variable {F A L H} (h : Hard F A L H)
include h

private theorem Hard.no_unit : ¬ HasUnit F A :=
  fun u => h.hard (unit_cap (m := 6) h.s.toState h.sub u (Nat.le_of_eq h.len))

private theorem Hard.both {l} (a : l.1 ∈ L) (hit : Occurs F l) : 2 ≤ freq F (flip l) := by
  have x := occurs_iff.mp hit
  have i := freq_add F l
  have j := freq_add F (flip l)
  have len := h.len
  have e : L.length-1 = 3 := by rw [h.dim]
  by_cases other : Occurs F (flip l)
  · have y := occurs_iff.mp other
    obtain ⟨D,d,q⟩ := other
    by_cases large : freq F l ≥ 4
    · have p := three_six (h.s.unset a) (List.Subset.trans drop_sub h.sub)
        (by rw [List.length_erase_of_mem a,e]) (by omega)
      have t := by_clauses 3 (h.s.set a).toState (List.Subset.trans drop_sub h.sub) (by omega)
      exact False.elim (h.hard (split p t (by decide)))
    by_cases r : Repeated F (flip l)
    · exact r.two
    have n : ¬ D l := fun p => (h.live D d).opposite p q
    have t := bounded_elim (m := 6) (k := 5) h.s h.sub a d q n r (Nat.le_of_eq h.len) (by rw [e]; exact three_six)
    exact False.elim (h.hard (t.mono (by omega)))
  · have f : Free A l := ⟨h.s.free _ a _,h.s.free _ a _⟩
    have u := forget (h.s.toState.branch f) f (fun D d q => other ⟨D,drop_sub d,q⟩)
    exact False.elim (h.hard ((by_clauses 6 u (List.Subset.trans drop_sub h.sub) (by omega)).mono
      (by decide)))

private theorem Hard.left {l} (a : l.1 ∈ L) (hit : Occurs F l) : 2 ≤ freq F l := by
  have := h.both a hit
  have t := h.both (l := flip l) a (occurs_iff.mpr (by omega))
  rwa [flip_flip] at t

/-- Satisfying a literal of a binary clause cannot remove three inputs.
The opposite branch already has a unit, so four steps suffice there. -/
private theorem Hard.binary {l} (a : l.1 ∈ L) {C} (c : C ∈ F)
    (p : C l) (w : (vars C L).length ≤ 2) : freq F l = 2 := by
  have x := h.left a ⟨C,c,p⟩
  have y := h.both a ⟨C,c,p⟩
  have i := freq_add F l
  have j := freq_add F (flip l)
  have len := h.len
  obtain ⟨m,v,t⟩ := small h.s h.live a C c p w
  have u := unit_cap (m := 4) (h.s.unset a).toState (List.Subset.trans drop_sub h.sub)
    ⟨C,m,v,short_one (h.s.unset a) m v t⟩ (by omega)
  by_cases big : 3 ≤ freq F l
  · have r := by_clauses 4 (h.s.set a).toState (List.Subset.trans drop_sub h.sub) (by omega)
    exact False.elim (h.hard (split u r (by decide)))
  omega

/-- The other literal of a binary clause becomes singular in the branch
where this clause is removed. Hence each branch must cost exactly four. -/
private theorem Hard.pair {l} (a : l.1 ∈ L) (hit : Occurs (binaries F L) l) :
    freq F l = 2 ∧ freq F (flip l) = 2 ∧ freq (binaries F L) l ≤ 1 := by
  obtain ⟨C,c,p⟩ := hit
  obtain ⟨m,b⟩ := List.mem_filter.mp c
  have w := of_decide_eq_true b
  have u := h.binary a m p w
  have v := h.both a ⟨C,m,p⟩
  have i := freq_add F l
  have j := freq_add F (flip l)
  have len := h.len
  obtain ⟨k,q,n⟩ : ∃ k, C k ∧ ¬ add l A k := by
    exact byContradiction fun no => h.no_unit ⟨C,m,h.live C m,l,
      fun k q => byContradiction fun t => no ⟨k,q,t⟩⟩
  have km := (h.s.scope C m k q).resolve_left (fun t => n (Or.inr t))
  have g : Free (add (flip l) A) k := by
    have f : Free A k := ⟨h.s.free _ km _,h.s.free _ km _⟩
    constructor
    · rintro (rfl | t)
      · exact (h.live C m).opposite p q
      · exact f.1 t
    · rintro (e | t)
      · exact n (Or.inl (by simpa using congrArg flip e))
      · exact f.2 t
  have k2 := h.binary km m q w
  have ko := h.both km ⟨C,m,q⟩
  have dec := freq_decrease m p q
  have t := five_sparse (h.s.set a).toState (List.Subset.trans drop_sub h.sub)
    (by omega) (free_flip g) (freq_survives m p ((h.live C m).opposite q) (by omega))
    (by rw [flip_flip]; intro z; have := z.two; omega)
  have hard : ¬ Prove H (add l A) 3 := fun x => h.hard (split x t (by decide))
  refine ⟨u,?_,few_binary h.s h.sub h.live a (by omega) h.dim hard m p w⟩
  by_cases big : 3 ≤ freq F (flip l)
  · exact False.elim (hard (by_clauses 4 (h.s.unset a).toState
      (List.Subset.trans drop_sub h.sub) (by omega)))
  omega

omit h in
noncomputable def mass (F : CNF) (L : List Nat) (i : Nat) :=
  2 * (freq F (i,true) + freq F (i,false)) +
    freq (binaries F L) (i,true) + freq (binaries F L) (i,false)

private theorem Hard.limit (i) (a : i ∈ L) : mass F L i ≤ 10 := by
  unfold mass
  by_cases x : Occurs (binaries F L) (i,true)
  · have ⟨p,q,z⟩ := h.pair a x
    change freq F (i,false) = 2 at q
    by_cases y : Occurs (binaries F L) (i,false)
    · have := (h.pair a y).2.2; omega
    · rw [occurs_iff] at y; omega
  rw [occurs_iff] at x
  by_cases y : Occurs (binaries F L) (i,false)
  · have ⟨p,q,z⟩ := h.pair a y
    change freq F (i,true) = 2 at q
    omega
  rw [occurs_iff] at y
  have sum : freq F (i,true) + freq F (i,false) ≤ 5 := by
    by_cases big : 6 ≤ freq F (i,true) + freq F (i,false)
    · have len := h.len
      have j := freq_add F (i,true)
      have k := freq_add F (i,false)
      have pos : 2 ≤ freq F (i,true) := by
        by_cases p : 0 < freq F (i,true)
        · exact h.left a (occurs_iff.mpr p)
        exact h.both (l := (i,false)) a (occurs_iff.mpr (by omega))
      have neg : 2 ≤ freq F (i,false) := h.both (l := (i,true)) a (occurs_iff.mpr (by omega))
      have bound {l} (m : l.1 ∈ L) (t : 2 ≤ freq F l) :
          Prove H (add (flip l) A) (if 4 ≤ freq F l then 2 else if 3 ≤ freq F l then 3 else 5) := by
        have := freq_add F l
        have z := (h.s.set m).toState
        have s := List.Subset.trans (drop_sub (l := l)) h.sub
        split
        · exact by_clauses 3 z s (by omega)
        split
        · exact by_clauses 4 z s (by omega)
        · exact by_clauses 5 z s (by omega)
      exact False.elim (h.hard (split (l := (i,false)) (bound a pos) (bound a neg)
        (by (repeat' split) <;> omega)))
    omega
  omega

omit h

/-- Charge three per occurrence in a binary clause and two otherwise. -/
noncomputable def charge (C : Clause) (L : List Nat) :=
  if (vars C L).length ≤ 2 then 3 else 2

private theorem mass_add (C F L i) :
    mass F L i + (if C (i,true) ∨ C (i,false) then charge C L else 0) ≤
    mass (C :: F) L i := by
  by_cases a : C (i,true) <;> by_cases b : C (i,false) <;>
    by_cases w : (vars C L).length ≤ 2 <;>
    simp [mass,freq,binaries,charge,a,b,w] <;> omega

private theorem mass_row (C F L R) :
    (R.map (mass F L)).sum + (vars C R).length * charge C L ≤
    (R.map (mass (C :: F) L)).sum := by
  induction R with
  | nil => simp [vars]
  | cons i R ih =>
    have t := mass_add C F L i
    have e : (vars C (i :: R)).length * charge C L =
        (vars C R).length * charge C L + (if C (i,true) ∨ C (i,false) then charge C L else 0) := by
      by_cases a : C (i,true) ∨ C (i,false) <;> simp [vars,a,Nat.succ_mul]
    rw [e]
    simp only [List.map_cons,List.sum_cons]; omega

private theorem minimum (F : CNF) (L) (w : ∀ C ∈ F, 2 ≤ (vars C L).length) :
    6 * F.length ≤ (L.map (mass F L)).sum := by
  induction F with
  | nil => simp
  | cons C F ih =>
    have := ih (fun D d => w D (List.mem_cons_of_mem _ d))
    have := mass_row C F L L
    have q : 6 ≤ (vars C L).length * charge C L := by
      have := w C List.mem_cons_self
      unfold charge; split <;> omega
    rw [List.length_cons]; omega

include h in
private theorem Hard.impossible : False := by
  have maxSum (R : List Nat) (sub : R ⊆ L) : (R.map (mass F L)).sum ≤ 10*R.length := by
    induction R with
    | nil => simp
    | cons i R ih =>
      have := ih (List.cons_subset.mp sub).2
      have := h.limit i (List.cons_subset.mp sub).1
      rw [List.map_cons,List.sum_cons,List.length_cons]; omega
  have a := maxSum L (List.Subset.refl _)
  have b := minimum F L (fun C c => Nat.le_of_not_gt fun t =>
    h.no_unit ⟨C,c,h.live C c,short_one h.s c (h.live C c) (by omega)⟩)
  rw [h.dim] at a
  rw [h.len] at b
  omega

end FourSeven

theorem four_seven : Solves 4 7 8 := by
  intro F A L H s sub e len
  obtain ⟨G,g,le,z,live⟩ := s.toState.prune
  have gh := List.Subset.trans g sub
  by_cases short : G.length ≤ 6
  · exact (by_clauses 6 z gh short).mono (by decide)
  have t : Problem G A L := ⟨z,s.nd,s.free,fun C c => s.scope C (g c)⟩
  exact byContradiction fun h => FourSeven.Hard.impossible ⟨t,gh,live,by omega,e,h⟩

end Beavers.Small
