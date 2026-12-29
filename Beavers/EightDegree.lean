import Beavers.SevenUpper
import Beavers.LowDegree
import Beavers.FourSeven
import Beavers.Branch

/-! A hypothetical counterexample on five variables with eight clauses.
First constrain its literal frequencies, then count the incidences. -/
namespace Beavers.Small.Eight
open Classical

structure Bad (F A L) : Prop where
  core : Core F A L
  sat : Saturated F A L
  dim : L.length = 5
  len : F.length = 8
  hard : ¬ Prove F A 11

variable {F A L} (h : Bad F A L)
include h

theorem Bad.unit : ¬ HasUnit F A := by
  rintro ⟨C,c,v,t⟩
  by_cases closed : ∃ D ∈ F, Below D A
  · obtain ⟨D,d,p⟩ := closed; exact h.hard (Prove.leaf d p)
  obtain ⟨l,p,b,lt⟩ := unit_step h.core.toState (fun D d q => closed ⟨D,d,q⟩) c v t
  have := h.len
  exact h.hard (split (k := 0) (Prove.leaf c p) (seven b drop_sub (by omega)) (by decide))

theorem Bad.width {C} (c : C ∈ F) : 2 ≤ (vars C L).length :=
  Nat.le_of_not_gt fun t => h.unit ⟨C,c,h.core.live C c,
    short_one h.core.toProblem c (h.core.live C c) (by omega)⟩

private theorem Bad.singular {l} (a : l.1 ∈ L) (few : freq F (flip l) = 1) : False := by
  have b := h.core
  have f : Free A l := ⟨b.free _ a _,b.free _ a _⟩
  have len := h.len
  have thin : ¬ Repeated F (flip l) := fun r => by have := r.two; omega
  by_cases cheap : freq F l ≤ 3
  · obtain ⟨D,d,q⟩ := b.occurs (l := flip l) a
    have t := bounded_elim (m := 7) (k := 8) b.toProblem (List.Subset.refl _) a d q
      (fun z => (b.live D d).opposite z q) thin (by omega) (by rw [h.dim]; exact four_seven)
    exact h.hard (t.mono (by omega))
  have z := b.toState.branch f
  have := freq_add F l
  by_cases sh : HasUnit (dropLit F l) (add (flip l) A)
  · obtain ⟨j,jf,w,q,u,D,d,_,p,_⟩ := follow drop_sub h.unit f z thin sh
    have m := (b.scope D d j p).resolve_left jf.1
    have := occurs_iff.mp (b.occurs (l := flip j) m)
    have := freq_add F (flip j)
    exact h.hard (split (unit_cap (m := 6) (b.toState.other jf) drop_sub u (by omega))
      (by_clauses 3 w (List.Subset.trans drop_sub drop_sub) (by omega)) (by decide))
  exact h.hard ((four_branch (m := 6) b.toState b.live f thin (by omega) (by omega) sh).mono
    (by decide))

theorem Bad.full : Full F L := by
  intro l a
  have := occurs_iff.mp (h.core.occurs (l := l) a)
  by_cases one : freq F l = 1
  · exact False.elim (h.singular (l := flip l) a (by rwa [flip_flip]))
  omega

theorem Bad.max_three (l : Lit) (a : l.1 ∈ L) : freq F l ≤ 3 := by
  have := h.full (flip l) a
  have := freq_add F l
  have := freq_add F (flip l)
  have := h.len
  have f : Free A l := ⟨h.core.free _ a _,h.core.free _ a _⟩
  exact Nat.le_of_not_gt fun big => h.hard
    (split (by_clauses 6 (h.core.toState.other f) drop_sub (by omega))
      (by_clauses 4 (h.core.toState.branch f) drop_sub (by omega)) (by decide))

theorem Bad.child {l} (a : l.1 ∈ L) :
    Core (dropLit F l) (add (flip l) A) (L.erase l.1) := by
  apply h.core.restrict h.sat a
  intro j u _
  have := h.max_three l a
  have := h.full (j,true) u
  have := h.full (j,false) u
  unfold degree; omega

/-- If one sign occurs three times, setting it true leaves a core of
deficiency one. The other branch must therefore cost seven steps. -/
theorem Bad.high {l} (a : l.1 ∈ L) (big : freq F (flip l) = 3) :
    freq F l = 2 ∧ ¬ Prove (dropLit F l) (add (flip l) A) 6 := by
  have t := h.child (l := flip l) a
  have := freq_add F (flip l)
  have := h.len
  have := h.dim
  have e : (L.erase (flip l).1).length = 4 := by simp only [flip,List.length_erase_of_mem a,h.dim]
  have p := t.one (by omega)
  rw [flip_flip,e] at p
  have hard : ¬ Prove (dropLit F l) (add (flip l) A) 6 :=
    fun z => h.hard (split (in_larger p drop_sub) (in_larger z drop_sub) (by decide))
  refine ⟨?_,hard⟩
  have := freq_add F l
  have := h.full l a
  by_cases large : 3 ≤ freq F l
  · exact False.elim (hard ((by_clauses 5 (h.child a).toState (List.Subset.refl _)
      (by omega)).mono (by decide)))
  omega

theorem Bad.low_binary {l C} (a : l.1 ∈ L) (c : C ∈ F) (p : C l)
    (w : (vars C L).length ≤ 2) : freq F l = 2 := by
  have := h.full l a
  have := h.max_three l a
  by_cases big : freq F l = 3
  · obtain ⟨low,hard⟩ := h.high (l := flip l) a (by rwa [flip_flip])
    rw [flip_flip] at hard
    have z := h.core.toProblem.unset a
    have m : C ∈ dropLit F (flip l) := in_drop.mpr ⟨c,(h.core.live C c).opposite p⟩
    have live : Live (add l A) C := by
      obtain ⟨v,u,g⟩ := h.core.live C c
      refine ⟨v,?_,g⟩
      rintro ⟨j,rfl | t,q⟩
      · exact g ⟨_,p,q⟩
      · exact u ⟨_,t,q⟩
    have y : l.1 ∈ vars C L := by
      refine mem_vars.mpr ⟨a,?_⟩
      obtain ⟨i,b⟩ := l
      cases b <;> simp [p]
    have := shrink_vars y h.core.nd
    have := freq_add F (flip l)
    have := h.len
    exact False.elim (hard (unit_cap (m := 5) z.toState (List.Subset.refl _)
      ⟨C,m,live,short_one z m live (by omega)⟩ (by omega)))
  omega

theorem Bad.partner {l C} (a : l.1 ∈ L) (big : freq F (flip l) = 3) (c : C ∈ F)
    (p : C l) {k} (m : k.1 ∈ L) (q : C k) (ne : k.1 ≠ l.1) : freq F k = 3 := by
  obtain ⟨lo,hard⟩ := h.high a big
  have := freq_add F l
  have := h.len
  have := (h.child a).six_regular (by omega) hard k ((List.mem_erase_of_ne ne).mpr m)
  have := freq_decrease c p q
  have := h.max_three k m
  omega

omit h

private theorem sum_bound {L : List Nat} {f : Nat → Nat} {m}
    (b : ∀ i ∈ L, f i ≤ m) : (L.map f).sum ≤ m*L.length := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have := ih (fun j a => b j (List.mem_cons_of_mem _ a))
    have := b i List.mem_cons_self
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]; omega

private theorem sum_erase (f : Nat → Nat) {i : Nat} {L : List Nat} (a : i ∈ L) :
    (L.map f).sum = f i + ((L.erase i).map f).sum := by
  induction L with
  | nil => contradiction
  | cons j L ih =>
    by_cases e : j = i
    · subst j; simp
    rw [List.erase_cons_tail (by simp [e]),List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    have := ih ((List.mem_cons.mp a).resolve_left (Ne.symm e))
    omega

private theorem incidence (C F L) :
    (L.map (degree F)).sum + (vars C L).length ≤ (L.map (degree (C :: F))).sum := by
  induction L with
  | nil => simp [vars]
  | cons i L ih =>
    have step : degree F i + (if C (i,true) ∨ C (i,false) then 1 else 0) ≤
        degree (C :: F) i := by
      by_cases a : C (i,true) <;> by_cases b : C (i,false) <;>
        simp [degree,freq,a,b] <;> omega
    have eq : (vars C (i :: L)).length =
        (vars C L).length + (if C (i,true) ∨ C (i,false) then 1 else 0) := by
      by_cases p : C (i,true) ∨ C (i,false) <;> simp [vars,p]
    rw [eq,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    omega

private theorem wide_sum {F L} (wide : ∀ C ∈ F, 3 ≤ (vars C L).length) :
    3*F.length ≤ (L.map (degree F)).sum := by
  induction F with
  | nil => simp
  | cons C F ih =>
    have := ih (fun D d => wide D (List.mem_cons_of_mem _ d))
    have := wide C List.mem_cons_self
    have := incidence C F L
    rw [List.length_cons]; omega

private theorem split_freq (F : CNF) (l k : Lit) :
    freq (F.filter fun C => decide (C l)) k + freq (dropLit F l) k = freq F k := by
  induction F with
  | nil => simp [freq,dropLit]
  | cons C F ih =>
    by_cases p : C l <;> by_cases q : C k <;> simp [freq,dropLit,p,q] at ih ⊢ <;> omega

/-- Count a family of selected signs, at most one per clause. -/
private theorem count_once {F : CNF} {L : List Nat} (k : Nat → Lit) (nd : L.Nodup)
    (one : ∀ C ∈ F, ∀ i ∈ L, ∀ j ∈ L, C (k i) → C (k j) → i = j) :
    (L.map fun i => freq F (k i)).sum ≤ F.length := by
  induction F with
  | nil =>
    clear nd one
    induction L with
    | nil => simp
    | cons i L ih => simpa [freq] using ih
  | cons C F ih =>
    have step := ih (fun D d => one D (List.mem_cons_of_mem _ d))
    have inc (R : List Nat) : (R.map fun i => freq (C :: F) (k i)).sum =
        (R.map fun i => freq F (k i)).sum + (R.filter fun i => decide (C (k i))).length := by
      induction R with
      | nil => simp
      | cons i R ih =>
        rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih]
        by_cases p : C (k i) <;> simp [freq,p] <;> omega
    have few : (L.filter fun i => decide (C (k i))).length ≤ 1 := by
      by_cases ex : ∃ i ∈ L, C (k i)
      · obtain ⟨i,a,p⟩ := ex
        have sub : (L.filter fun j => decide (C (k j))) ⊆ [i] := by
          intro j m
          obtain ⟨b,t⟩ := List.mem_filter.mp m
          exact List.mem_singleton.mpr (one C List.mem_cons_self j b i a (of_decide_eq_true t) p)
        exact (nd.sublist List.filter_sublist).length_le_of_subset sub
      · have : (L.filter fun i => decide (C (k i))) = [] :=
          List.eq_nil_iff_forall_not_mem.mpr fun i a =>
            ex ⟨i,(List.mem_filter.mp a).1,of_decide_eq_true (List.mem_filter.mp a).2⟩
        simp [this]
    rw [inc,List.length_cons]; omega

include h

theorem Bad.degree (i) (a : i ∈ L) : Small.degree F i ≤ 5 := by
  have x := h.max_three (i,true) a
  have y := h.max_three (i,false) a
  unfold Small.degree
  by_cases big : freq F (i,true) = 3
  · have := (h.high (l := (i,false)) a big).1
    omega
  omega

private theorem Bad.not_all_high : ¬ ∀ i ∈ L, Small.degree F i = 5 := by
  intro all
  let k := fun i => (i,decide (freq F (i,true) = 2))
  have p (i) (a : i ∈ L) : freq F (k i) = 2 ∧ freq F (flip (k i)) = 3 := by
    have x := h.max_three (i,true) a
    have y := h.max_three (i,false) a
    have := all i a
    unfold Small.degree at this
    by_cases t : freq F (i,true) = 2 <;> simp [k,t,flip] <;> omega
  have u := count_once (F := F) k h.core.nd (by
    intro C c i a j b x y
    apply byContradiction
    intro n
    have := h.partner (l := k i) a (p i a).2 c x (k := k j) b y (Ne.symm n)
    have := (p j b).1
    omega)
  rw [List.map_congr_left (g := fun _ => 2) (fun i a => (p i a).1)] at u
  have eq (R : List Nat) : (R.map fun _ => 2).sum = 2*R.length := by
    induction R with
    | nil => simp
    | cons i R ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons]; omega
  rw [eq,h.dim,h.len] at u; omega

/-- A low sign paired with a high one occurs in two clauses of width
at least three. They lose four other occurrences, one per variable.
That would force all five variables to have a high sign. -/
theorem Bad.regular (j : Lit) (m : j.1 ∈ L) : freq F j = 2 := by
  have := h.full j m
  have := h.max_three j m
  by_cases high : freq F j = 3
  · let l := flip j
    have a : l.1 ∈ L := m
    have big : freq F (flip l) = 3 := by simpa [l] using high
    obtain ⟨lo,hard⟩ := h.high a big
    let T := F.filter fun C => decide (C l)
    have len : T.length = 2 := lo
    have wide (C) (c : C ∈ T) : 3 ≤ (vars C L).length := by
      obtain ⟨d,p⟩ := List.mem_filter.mp c
      have two := h.width d
      have out : ∃ i ∈ vars C L, i ≠ l.1 := by
        apply byContradiction
        intro no
        have sub : vars C L ⊆ [l.1] := fun i b =>
          List.mem_singleton.mpr (byContradiction fun t => no ⟨i,b,t⟩)
        have := (h.core.nd.sublist List.filter_sublist).length_le_of_subset sub
        change (vars C L).length ≤ 1 at this; omega
      obtain ⟨i,b,n⟩ := out
      obtain ⟨r,t⟩ := mem_vars.mp b
      obtain ⟨u,q⟩ : ∃ u, C (i,u) := t.elim (fun v => ⟨true,v⟩) (fun v => ⟨false,v⟩)
      have := h.partner a big d (of_decide_eq_true p) r q n
      exact Nat.lt_of_not_ge (fun w => by have := h.low_binary r d q w; omega)
    have atPivot : Small.degree T l.1 ≤ 2 := by
      have z (i) (R : CNF) (v : ∀ C ∈ R, Live A C) : Small.degree R i ≤ R.length := by
        induction R with
        | nil => simp [Small.degree,freq]
        | cons D R ih =>
          have := ih (fun C c => v C (List.mem_cons_of_mem _ c))
          have u : D (i,true) → ¬ D (i,false) := fun t => (v D List.mem_cons_self).opposite t
          by_cases p : D (i,true) <;> by_cases q : D (i,false) <;>
            simp [Small.degree,freq,p,q] at this u ⊢ <;> omega
      exact Nat.le_trans (z _ T (fun C c => h.core.live C (List.mem_filter.mp c).1)) (Nat.le_of_eq len)
    have rest (i) (b : i ∈ L.erase l.1) : Small.degree T i + 4 = Small.degree F i := by
      have := h.len
      have := freq_add F l
      have twice := (h.child a).six_regular (by omega) hard
      have x := twice (i,true) b
      have y := twice (i,false) b
      have := split_freq F l (i,true)
      have := split_freq F l (i,false)
      unfold Small.degree T; omega
    have each (i) (b : i ∈ L.erase l.1) : Small.degree T i ≤ 1 := by
      have := rest i b
      have := h.degree i (List.mem_of_mem_erase b)
      omega
    exfalso
    apply h.not_all_high
    intro i b
    by_cases eq : i = l.1
    · subst i
      unfold Small.degree
      have e : freq F l + freq F (flip l) = freq F (l.1,true) + freq F (l.1,false) := by
        generalize l = v
        obtain ⟨r,x⟩ := v; cases x <;> simp [flip,Nat.add_comm]
      omega
    have mem := (List.mem_erase_of_ne eq).mpr b
    have w := wide_sum wide
    rw [sum_erase _ a,sum_erase _ mem] at w
    have d := sum_bound (L := (L.erase l.1).erase i) (f := Small.degree T)
      (m := 1) (fun x u => each x (List.mem_of_mem_erase u))
    rw [List.length_erase_of_mem mem,List.length_erase_of_mem a,h.dim] at d
    have := rest i mem
    have := each i mem
    omega
  omega

end Beavers.Small.Eight
