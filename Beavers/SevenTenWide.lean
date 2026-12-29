import Beavers.SevenTenStructure

/-! Ruling out a wide counterexample at (7,10). In a restriction with a
tree refutation, the final pivot has to occur very often. This forces
more literal occurrences than ten ternary clauses can supply. -/
namespace Beavers.Small.SevenTen
open Classical

private theorem finite_size {x y : Nat} (w : 3 ≤ x) (a : y ≤ 2) :
    2^(5-(x-y)) ≤ 4*2^y ∧ (2^(5-(x-y)) = 4*2^y → x = 3) := by
  have b : 2^(5-(x-y)) ≤ 2^(2+y) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add] at b
  refine ⟨b,fun e => ?_⟩
  apply Nat.le_antisymm _ w
  apply Nat.le_of_not_gt
  intro t
  have u : 2^(5-(x-y)) ≤ 2^(1+y) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add] at u
  have := Nat.two_pow_pos y
  omega

/-- On the five remaining coordinates a clause contributes at most 4,
8 or 16 points, according to how many of the two removed variables
it contains. Overestimate the case containing only the first by 4. -/
private theorem projected {G L l i} (nd : L.Nodup) (dim : L.length = 7)
    (a : l.1 ∈ L) (b : i ∈ L.erase l.1)
    (wide : ∀ C ∈ G, 3 ≤ (vars C L).length ∧ ¬ C l) :
    volume G ((L.erase l.1).erase i) ≤ 4*G.length + 8*freq G (flip l) + 4*degree G i ∧
    (volume G ((L.erase l.1).erase i) = 4*G.length + 8*freq G (flip l) + 4*degree G i →
      ∀ C ∈ G, (vars C L).length = 3 ∧ (C (flip l) → C (i,true) ∨ C (i,false))) := by
  induction G with
  | nil => simp [volume,degree,freq]
  | cons C G ih =>
    obtain ⟨t,eq⟩ := ih (fun D d => wide D (List.mem_cons_of_mem _ d))
    obtain ⟨w,n⟩ := wide C List.mem_cons_self
    let x := if C (flip l) then 1 else 0
    let y := if C (i,true) ∨ C (i,false) then 1 else 0
    have d : ((L.erase l.1).erase i).length = 5 := by
      rw [List.length_erase_of_mem b,List.length_erase_of_mem a,dim]
    have first : (vars C (L.erase l.1)).length + x = (vars C L).length := by
      by_cases p : C (flip l)
      · simpa [x,p] using width_drop (i := l.1) nd (lit_mem (l := flip l) a p)
      have out : l.1 ∉ vars C L := by
        intro u
        have v := (mem_vars.mp u).2
        obtain ⟨j,r⟩ := l
        cases r <;> simp [flip] at p n v <;> grind
      simp [width_keep nd out,x,p]
    have second : (vars C ((L.erase l.1).erase i)).length + y =
        (vars C (L.erase l.1)).length := by
      by_cases p : C (i,true) ∨ C (i,false)
      · simpa [y,p] using width_drop (nd.erase _) (mem_vars.mpr ⟨b,p⟩)
      have out : i ∉ vars C (L.erase l.1) := fun u => p (mem_vars.mp u).2
      simp [width_keep (nd.erase _) out,y,p]
    have row : 4*2^(x+y) ≤ 4+8*x+4*y ∧
        (4*2^(x+y) = 4+8*x+4*y → C (flip l) → C (i,true) ∨ C (i,false)) := by
      by_cases p : C (flip l) <;> by_cases q : C (i,true) ∨ C (i,false) <;> simp [x,y,p,q]
    obtain ⟨le,u⟩ := finite_size (y := x+y) w (by unfold x y; split <;> split <;> decide)
    have plus : freq (C :: G) (flip l) = freq G (flip l) + x := by
      by_cases p : C (flip l) <;> simp [x,freq,p]
    have more : degree G i + y ≤ degree (C :: G) i := by
      by_cases p : C (i,true) <;> by_cases q : C (i,false) <;>
        simp [y,degree,freq,p,q] <;> omega
    rw [volume_cons,d,List.length_cons,plus,
      show (vars C ((L.erase l.1).erase i)).length = (vars C L).length-(x+y) by omega]
    refine ⟨by omega,fun e D z => ?_⟩
    rcases List.mem_cons.mp z with rfl | m
    · exact ⟨u (by omega),row.2 (by omega)⟩
    exact eq (by omega) D m

namespace Bad

variable {F A L l} (h : Bad F A L) (wide : ∀ C ∈ F, 3 ≤ (vars C L).length)
include h wide

/-- After dropping the clauses containing a most frequent sign l, there
is a second most frequent sign k. Every occurrence of k survives, and
at least one of the opposite occurrences of l contains k. -/
private theorem next (a : l.1 ∈ L) (big : 3 ≤ freq F l)
    (top : ∀ j : Lit, j.1 ∈ L → freq F j ≤ freq F l) :
    ∃ k : Lit, k.1 ∈ L.erase l.1 ∧ freq F k = freq F l ∧
      freq (dropLit F l) k = freq F l ∧ freq (dropLit F l) (flip k) = 2 ∧
      freq (dropLit F k) (flip l) ≤ 1 ∧
      ∀ C ∈ dropLit F l, (vars C L).length = 3 := by
  have side := h.core.toProblem.set a
  have dim : (L.erase l.1).length = 6 := by rw [List.length_erase_of_mem a,h.size]
  have := h.max l a
  have := h.ten
  have := freq_add F l
  obtain ⟨i,m,v⟩ := side.root_volume (h.sat l a) (by omega) (by omega) (h.tight a big)
  rw [dim] at v
  obtain ⟨bound,eq⟩ := projected (l := l) (G := dropLit F l) h.core.nd h.size a m
    (fun C c => ⟨wide C (drop_sub c),(in_drop.mp c).2⟩)
  have := h.low l a big
  have := freq_drop (F := F) (l := l) (j := flip l)
  have im := List.mem_of_mem_erase m
  have lo : freq F (i,true) ≤ 2 ∨ freq F (i,false) ≤ 2 := by
    exact or_iff_not_imp_left.mpr fun t => h.low (i,true) im (by omega)
  have x := top (i,true) im
  have y := top (i,false) im
  have u := freq_drop (F := F) (l := l) (j := (i,true))
  have w := freq_drop (F := F) (l := l) (j := (i,false))
  unfold degree at bound eq
  have all := eq (by omega)
  obtain ⟨k,e,p,q,r⟩ : ∃ k : Lit, k.1 = i ∧ freq F k = freq F l ∧
      freq (dropLit F l) k = freq F l ∧ freq (dropLit F l) (flip k) = 2 := by
    rcases lo with t | t
    · exact ⟨(i,false),rfl,by omega,by omega,by change freq _ (i,true) = 2; omega⟩
    exact ⟨(i,true),rfl,by omega,by omega,by change freq _ (i,false) = 2; omega⟩
  subst i
  refine ⟨k,m,p,q,r,?_,fun C c => (all C c).1⟩
  have hit : ∃ C ∈ F, C (flip l) ∧ C k := by
    apply byContradiction
    intro no
    have ne : l.1 ≠ k.1 := fun e => h.core.nd.not_mem_erase (e.symm ▸ m)
    have z := h.core.shared_degree (l := flip l) (k := flip k) h.sat a im ne (by
      intro C c t
      have n : ¬ C k := fun s => no ⟨C,c,t,s⟩
      have b : ¬ C l := fun x => (h.core.live C c).opposite x t
      have g := (all C (in_drop.mpr ⟨c,b⟩)).2 t
      obtain ⟨j,o⟩ := k
      cases o <;> simp [flip] at g n ⊢ <;> grind)
    change degree F l.1 ≤ _ at z
    rw [degree_eq F l] at z
    have := h.low k im (by omega)
    omega
  obtain ⟨C,c,t,s⟩ := hit
  have := freq_decrease c s t
  omega

private theorem max_three (l : Lit) (a : l.1 ∈ L) : freq F l ≤ 3 := by
  have := h.max l a
  apply Nat.le_of_not_gt
  intro t
  obtain ⟨k,m,p,q,r,y,_⟩ := h.next wide a (by omega)
    (fun j b => Nat.le_trans (h.max j b) t)
  have size := h.ten
  have := freq_add F l
  have := freq_add (dropLit F l) k
  have s := (h.core.toProblem.set a).set (l := k) m
  have v := s.volume_le
  rw [List.length_erase_of_mem m,List.length_erase_of_mem a,h.size] at v
  have b := (projected (l := l) (G := dropLit (dropLit F l) k) h.core.nd h.size a m
    (fun C c => ⟨wide C (drop_sub (drop_sub c)),(in_drop.mp (drop_sub c)).2⟩)).1
  have e : dropLit (dropLit F l) k = dropLit (dropLit F k) l := by
    simp [dropLit,List.filter_filter,Bool.and_comm]
  have := freq_drop (F := dropLit F k) (l := l) (j := flip l)
  rw [← e] at this
  have z : freq (dropLit (dropLit F l) k) k = 0 := by
    simp [freq,dropLit,List.filter_filter]; grind
  have := freq_drop (F := dropLit F l) (l := k) (j := flip k)
  rw [degree_eq _ k] at b
  omega

omit h wide in
private theorem count {F A L} (live : ∀ C ∈ F, Live A C)
    (all : ∀ C ∈ F, (vars C L).length = 3) : (L.map (degree F)).sum = 3*F.length := by
  induction F with
  | nil =>
    clear live all
    induction L with
    | nil => simp
    | cons i L ih => simp [degree,freq] at ih ⊢; exact ih
  | cons C F ih =>
    have step := ih (fun D d => live D (List.mem_cons_of_mem _ d))
      (fun D d => all D (List.mem_cons_of_mem _ d))
    have row (K : List Nat) : (K.map (degree (C :: F))).sum =
        (K.map (degree F)).sum + (vars C K).length := by
      induction K with
      | nil => simp [vars]
      | cons i K ih =>
        rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih]
        have := (live C List.mem_cons_self).opposite (l := (i,true))
        by_cases a : C (i,true) <;> by_cases b : C (i,false) <;>
          simp [degree,freq,vars,a,b,flip] at this ⊢ <;> omega
    rw [row,step,all C List.mem_cons_self,List.length_cons,Nat.mul_succ]

private theorem impossible : False := by
  have dim := h.size
  have len := h.ten
  obtain ⟨l,a,big⟩ : ∃ l : Lit, l.1 ∈ L ∧ 3 ≤ freq F l := by
    apply byContradiction
    intro no
    have le (j : Lit) (b : j.1 ∈ L) : freq F j ≤ 2 :=
      Nat.le_of_not_gt fun t => no ⟨j,b,t⟩
    have := Eight.sum_bound (f := degree F) (L := L) (m := 4)
      (fun i a => Nat.add_le_add (le (i,true) a) (le (i,false) a))
    have := Eight.wide_sum wide
    omega
  have top (j : Lit) (b : j.1 ∈ L) := Nat.le_trans (h.max_three wide j b) big
  obtain ⟨k,b,p,q,_,y,x⟩ := h.next wide a big top
  have m := List.mem_of_mem_erase b
  obtain ⟨j,c,r,t,o,_,z⟩ := h.next wide m (show 3 ≤ freq F k by omega)
    (fun j u => by rw [p]; exact top j u)
  have different : j.1 ≠ l.1 := by
    intro e
    by_cases eq : j = l
    · subst j
      omega
    have f : j = flip l := byContradiction fun n => ne_of_flip eq n e
    rw [f] at t
    omega
  have all := count h.core.live (L := L) (by
    intro C u
    by_cases v : C l
    · exact z C (in_drop.mpr ⟨u,fun w => by have := freq_decrease u v w; omega⟩)
    exact x C (in_drop.mpr ⟨u,v⟩))
  have rest (K : List Nat) (sub : K ⊆ L) : 4*K.length ≤ (K.map (degree F)).sum := by
    induction K with
    | nil => simp
    | cons i K ih =>
      obtain ⟨u,v⟩ := List.cons_subset.mp sub
      have := ih v
      have := h.high i u
      rw [List.length_cons,List.map_cons,List.sum_cons]; omega
  have jmem := (List.mem_erase_of_ne different).mpr (List.mem_of_mem_erase c)
  have jmem' : j.1 ∈ (L.erase l.1).erase k.1 :=
    (List.mem_erase_of_ne (h.core.nd.mem_erase_iff.mp c).1).mpr jmem
  rw [Eight.sum_erase _ a,Eight.sum_erase _ b,Eight.sum_erase _ jmem',
    degree_eq F l,degree_eq F k,degree_eq F j] at all
  have left := rest (((L.erase l.1).erase k.1).erase j.1) (fun _ m =>
    List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase m)))
  rw [List.length_erase_of_mem jmem',List.length_erase_of_mem b,List.length_erase_of_mem a] at left
  have := h.full (flip l) a
  have := h.full (flip k) m
  have := h.full (flip j) (List.mem_of_mem_erase c)
  omega

omit wide in
theorem binary : ∃ C ∈ F, (vars C L).length ≤ 2 := by
  apply byContradiction
  intro no
  exact h.impossible fun C c => Nat.lt_of_not_ge (fun e => no ⟨C,c,e⟩)

end Bad
end Beavers.Small.SevenTen
