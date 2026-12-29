import Beavers.Shared
import Beavers.SingularWidth

/-! Count how many clauses touch a nonempty set of active variables.
Project just those clauses onto the set. They are unsatisfiable, since
a model could otherwise be combined with a private assignment. -/
namespace Beavers.Small
open Classical

theorem Core.one_low {F A L} (s : Core F A L) (pos : 0 < L.length)
    (len : F.length = L.length+1) : ∃ i ∈ L, degree F i ≤ 2 := by
  obtain ⟨G,g,sat,e,_,count⟩ := s.saturate_freq
  obtain ⟨i,a,h⟩ := g.pivot sat pos
  have := (h true).2.2
  have := (h false).2.2
  have := count (i,true)
  have := count (i,false)
  exact ⟨i,a,by unfold degree; omega⟩

namespace Expansion

def Touch (T : List Nat) (C : Clause) := ∃ l, C l ∧ l.1 ∈ T

def part (T : List Nat) (C : Clause) : Clause := fun l => C l ∧ l.1 ∈ T

noncomputable def cut (F : CNF) (T : List Nat) : CNF :=
  (F.filter fun C => decide (Touch T C)).map (part T)

variable {F A L T U C}

theorem mem (c : C ∈ F) (t : Touch T C) : part T C ∈ cut F T :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨c,decide_eq_true t⟩)

theorem src (c : C ∈ cut F T) : ∃ D ∈ F, Touch T D ∧ part T D = C := by
  obtain ⟨D,d,rfl⟩ := List.mem_map.mp c
  obtain ⟨m,p⟩ := List.mem_filter.mp d
  exact ⟨D,m,of_decide_eq_true p,rfl⟩

def join (T : List Nat) (v w : Assignment) : Assignment :=
  fun i => if i ∈ T then w i else v i

theorem outside {v w} (p : ¬ Touch T C) (h : Sat v C) : Sat (join T v w) C := by
  obtain ⟨l,u,b⟩ := h
  have n : l.1 ∉ T := fun a => p ⟨_,u,a⟩
  exact ⟨l,u,by simp [join,n,b]⟩

theorem inside {v w} (h : Sat w (part T C)) : Sat (join T v w) C := by
  obtain ⟨l,⟨u,a⟩,b⟩ := h
  exact ⟨l,u,by simp [join,a,b]⟩

theorem valid (s : Core F A L) (sub : T ⊆ L) {v w} (q : ¬ Sat v A) :
    ¬ Sat (join T v w) A := by
  rintro ⟨l,u,b⟩
  have n : l.1 ∉ T := fun a => s.free _ (sub a) _ u
  exact q ⟨l,u,by simpa [join,n] using b⟩

theorem problem (s : Core F A L) (sub : T ⊆ L) (nd : T.Nodup) (pos : 0 < T.length) :
    Problem (cut F T) empty T := by
  refine ⟨⟨⟨fun _ => false,by simp [Sat,empty]⟩,?_⟩,nd,fun _ _ _ => id,?_⟩
  · intro w _ m
    obtain ⟨i,a⟩ := List.exists_mem_of_length_pos pos
    obtain ⟨C,c,b,p⟩ := s.active _ (sub a)
    obtain ⟨v,q,_,good⟩ := s.private_point c
    apply s.cover (join T v w) (valid s sub q)
    intro D d
    by_cases t : Touch T D
    · exact inside (m _ (mem d t))
    exact outside t (good D d (by rintro rfl; exact t ⟨_,p,a⟩))
  · intro C c l p
    obtain ⟨D,_,_,rfl⟩ := src c
    exact Or.inr p.2

private theorem length_split {α} (P : α → Prop) (xs : List α) :
    (xs.filter fun x => decide (P x)).length + (xs.filter fun x => decide (¬ P x)).length =
      xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => by_cases h : P x <;> simp [h] at * <;> omega

theorem size_diff {T K : List Nat} (nd : T.Nodup) (kd : K.Nodup) (sub : K ⊆ T) :
    K.length + (T.filter fun i => decide (i ∉ K)).length = T.length := by
  have e : (T.filter fun i => decide (i ∈ K)).length = K.length := by
    apply Nat.le_antisymm
    · exact (nd.sublist List.filter_sublist).length_le_of_subset
        (fun {_} a => of_decide_eq_true (List.mem_filter.mp a).2)
    exact kd.length_le_of_subset (fun {_} a => List.mem_filter.mpr ⟨sub a,decide_eq_true a⟩)
  rw [← e]
  clear sub nd e
  induction T with
  | nil => simp
  | cons i T ih =>
    by_cases h : i ∈ K <;> simp [h] at ih ⊢ <;> omega

private theorem degree_cut {i} (a : i ∈ T) : degree (cut F T) i = degree F i := by
  induction F with
  | nil => simp [degree,freq,cut]
  | cons C F ih =>
    by_cases p : Touch T C
    · by_cases x : C (i,true) <;> by_cases y : C (i,false) <;>
        simp [degree,freq,cut,p,part,a,x,y] at ih ⊢ <;> omega
    have no (b) : ¬ C (i,b) := fun h => p ⟨_,h,a⟩
    simp [degree,freq,cut,p,no] at ih ⊢
    exact ih

private theorem disjoint {H K} (g : Core H empty K) (h : H ⊆ cut F T)
    (sub : U ⊆ T) (sep : ∀ i ∈ U, i ∉ K) :
    H.length + (cut F U).length ≤ (cut F T).length := by
  have e : ((cut F T).filter fun C => decide (Touch U C)).length = (cut F U).length := by
    unfold cut
    rw [List.filter_map,List.length_map,List.length_map,List.filter_filter]
    congr 2
    funext C
    simp only [Function.comp_apply]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨l,⟨p,_⟩,a⟩,_⟩
      exact ⟨l,p,a⟩
    rintro ⟨l,p,a⟩
    exact ⟨⟨l,⟨p,sub a⟩,a⟩,l,p,sub a⟩
  have t := length_split (Touch U) (cut F T)
  have le : H.length ≤ ((cut F T).filter fun C => decide (¬ Touch U C)).length := by
    apply g.nodup.length_le_of_subset
    intro C c
    refine List.mem_filter.mpr ⟨h c,decide_eq_true ?_⟩
    rintro ⟨l,p,a⟩
    exact sep _ a ((g.scope C c l p).resolve_left id)
  omega

private theorem degree_le {G H : CNF} (nd : G.Nodup) (sub : G ⊆ H) (i) :
    degree H i + G.length ≤ degree G i + H.length
      + (H.filter fun C => decide (C (i,true) ∧ C (i,false))).length := by
  let P (C : Clause) := C (i,true) ∨ C (i,false)
  have eq (R : CNF) : degree R i + (R.filter fun C => decide (¬ P C)).length =
      R.length + (R.filter fun C => decide (C (i,true) ∧ C (i,false))).length := by
    induction R with
    | nil => rfl
    | cons C R ih =>
      by_cases a : C (i,true) <;> by_cases b : C (i,false) <;>
        simp [degree,freq,P,a,b] at ih ⊢ <;> omega
  have le : (G.filter fun C => decide (¬ P C)).length ≤
      (H.filter fun C => decide (¬ P C)).length := by
    apply (nd.sublist List.filter_sublist).length_le_of_subset
    intro C c
    have := List.mem_filter.mp c
    exact List.mem_filter.mpr ⟨sub this.1,this.2⟩
  have := eq H
  have := eq G
  omega

/-- Under a minimum degree of four each set of variables touches
at least two more clauses than its size. At equality the projection
is minimally unsatisfiable and uses every variable in the set. -/
theorem expand (s : Core F A L) (high : ∀ i ∈ L, 4 ≤ degree F i)
    (nd : T.Nodup) (sub : T ⊆ L) (pos : 0 < T.length) :
    T.length + 2 ≤ (cut F T).length ∧
    ((cut F T).length ≤ T.length+2 → Core (cut F T) empty T) := by
  induction T using (measure (fun R : List Nat => R.length)).wf.induction with
  | h T ih =>
    obtain ⟨H,K,h,le,k,kl,g⟩ := (problem s sub nd pos).core
    have lt := g.tarsi
    have kp : 0 < K.length := by
      obtain ⟨C,c⟩ := List.exists_mem_of_length_pos g.toState.pos
      obtain ⟨D,d,⟨l,p,a⟩,e⟩ := src (h c)
      subst C
      exact List.length_pos_of_mem ((g.scope _ c _ ⟨p,a⟩).resolve_left id)
    let U := T.filter fun i => decide (i ∉ K)
    have sum : K.length + U.length = T.length := size_diff nd g.nd k
    by_cases pu : 0 < U.length
    · have u : U ⊆ T := List.filter_sublist.subset
      have aux := (ih U (by change U.length < T.length; omega)
        (nd.sublist List.filter_sublist) (List.Subset.trans u sub) pu).1
      have := disjoint g h u (fun _ a => of_decide_eq_true (List.mem_filter.mp a).2)
      exact ⟨by omega,by intro; omega⟩
    have eq : K.length = T.length := by omega
    have back : T ⊆ K := by
      intro i m
      exact byContradiction fun n => pu (List.length_pos_of_mem
        (show i ∈ U from List.mem_filter.mpr ⟨m,decide_eq_true n⟩))
    by_cases room : T.length+2 < (cut F T).length
    · exact ⟨by omega,by omega⟩
    by_cases low : H.length = K.length+1
    · obtain ⟨i,b,d⟩ := g.one_low kp low
      have e : ((cut F T).filter fun C => decide (C (i,true) ∧ C (i,false))) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro C c
        obtain ⟨m,p⟩ := List.mem_filter.mp c
        obtain ⟨D,r,_,rfl⟩ := src m
        obtain ⟨x,y⟩ := of_decide_eq_true p
        exact (s.live _ r).opposite x.1 y.1
      have f := degree_le g.nodup h i
      rw [e,List.length_nil,degree_cut (k b)] at f
      have := high i (sub (k b))
      omega
    have all : cut F T ⊆ H := by
      intro C c
      apply byContradiction
      intro no
      have z := g.nodup.length_le_of_subset (l₂ := (cut F T).erase C)
        (fun {_} m => (List.mem_erase_of_ne (by rintro rfl; contradiction)).mpr (h m))
      rw [List.length_erase_of_mem c] at z
      omega
    refine ⟨by omega,fun _ => ⟨problem s sub nd pos,?_,?_⟩⟩
    · intro X x y
      have := g.minimal X (List.Subset.trans x all) y
      omega
    intro i a
    obtain ⟨C,c,b,p⟩ := g.active _ (back a)
    exact ⟨C,h c,b,p⟩

end Expansion
end Beavers.Small
