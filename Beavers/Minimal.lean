import Beavers.Eliminate

/-! Working with minimally unsatisfiable subproblems. The variable list
of a core contains exactly the variables still in use. -/
namespace Beavers.Small
open Classical

def Minimal (F : CNF) (A : Clause) :=
  ∀ G : CNF, G ⊆ F → State G A → F.length ≤ G.length

structure Core (F : CNF) (A : Clause) (L : List Nat) : Prop extends Problem F A L where
  minimal : Minimal F A
  active : ∀ i ∈ L, Uses F i

theorem Problem.core {F A L} (s : Problem F A L) :
    ∃ G K, G ⊆ F ∧ G.length ≤ F.length ∧ K ⊆ L ∧ K.length ≤ L.length ∧ Core G A K := by
  induction F using (measure (fun X : CNF => X.length)).wf.induction with
  | h F ih =>
    by_cases sm : ∃ G : CNF, G ⊆ F ∧ State G A ∧ G.length < F.length
    · obtain ⟨G,g,u,l⟩ := sm
      obtain ⟨H,K,a,b,c,d,z⟩ := ih G l ⟨u,s.nd,s.free,fun C x => s.scope C (g x)⟩
      exact ⟨H,K,List.Subset.trans a g,by omega,c,d,z⟩
    let K := L.filter fun i => decide (Uses F i)
    have sub : K ⊆ L := List.filter_sublist.subset
    refine ⟨F,K,List.Subset.refl _,Nat.le_refl _,sub,List.length_filter_le ..,
      ⟨s.toState,s.nd.sublist List.filter_sublist,fun i a => s.free i (sub a),?_⟩,?_,?_⟩
    · intro C c l p
      exact (s.scope C c l p).imp_right fun a =>
        List.mem_filter.mpr ⟨a,decide_eq_true ⟨C,c,l.2,p⟩⟩
    · exact fun G g u => Nat.le_of_not_gt (fun h => sm ⟨G,g,u,h⟩)
    · exact fun i a => of_decide_eq_true (List.mem_filter.mp a).2

theorem Core.live {F A L} (s : Core F A L) : ∀ C ∈ F, Live A C := by
  obtain ⟨G,g,_,z,v⟩ := s.toState.prune
  intro C c
  apply byContradiction
  intro no
  let T := F.filter fun X => decide (Live A X)
  have t : State T A := ⟨s.valid,fun a b m => z.cover a b fun X x =>
    m X (List.mem_filter.mpr ⟨g x,decide_eq_true (v X x)⟩)⟩
  have eq : T = F := List.filter_sublist.eq_of_length_le (s.minimal T List.filter_sublist.subset t)
  exact no (of_decide_eq_true (List.mem_filter.mp (show C ∈ T by rw [eq]; exact c)).2)

theorem Core.occurs {F A L l} (s : Core F A L) (a : l.1 ∈ L) : Occurs F l := by
  apply byContradiction
  intro no
  have o : Occurs F (flip l) := by
    obtain ⟨C,c,b,p⟩ := s.active _ a
    have ne : b ≠ l.2 := by rintro rfl; exact no ⟨C,c,p⟩
    exact ⟨C,c,by change C (l.1,!l.2); cases b <;> cases h : l.2 <;> simp_all⟩
  have z := s.toProblem.pure (b := !l.2) a (by
    intro D d h; rw [Bool.not_not] at h; exact no ⟨D,d,h⟩)
  have le : F.length ≤ (dropLit F (flip l)).length := s.minimal _ drop_sub z.toState
  have := occurs_iff.mp o
  have := freq_add F (flip l)
  omega

/-- Each clause in G contains some clause from F. -/
def Strengthens (F G : CNF) := ∀ C ∈ G, ∃ D ∈ F, Below D C

theorem Strengthens.support {F G} (t : Strengthens F G) {T} (sub : T ⊆ G) :
    ∃ S : CNF, S ⊆ F ∧ S.length = T.length ∧ Strengthens S T := by
  induction T with
  | nil => exact ⟨[],by simp,by simp,by simp [Strengthens]⟩
  | cons C T ih =>
    obtain ⟨c,m⟩ := List.cons_subset.mp sub
    obtain ⟨D,d,p⟩ := t C c
    obtain ⟨S,h,e,b⟩ := ih m
    refine ⟨D :: S,by simp [List.cons_subset,d,h],by simp [e],?_⟩
    intro E a
    rcases List.mem_cons.mp a with rfl | a
    · exact ⟨D,List.mem_cons_self,p⟩
    obtain ⟨J,j,w⟩ := b E a
    exact ⟨J,List.mem_cons_of_mem _ j,w⟩

theorem Strengthens.minimal {F G A} (t : Strengthens F G) (l : G.length = F.length)
    (m : Minimal F A) : Minimal G A := by
  intro T x z
  obtain ⟨S,h,e,b⟩ := t.support x
  rw [l,← e]
  apply m S h
  refine ⟨z.valid,fun v q a => z.cover v q ?_⟩
  intro C c
  obtain ⟨D,d,p⟩ := b C c
  obtain ⟨j,u,w⟩ := a D d
  exact ⟨j,p _ u,w⟩

theorem Strengthens.prove {F G A k} (t : Strengthens F G) (p : Prove G A k) : Prove F A k := by
  obtain ⟨H,r,C,d,c,a,h⟩ := p
  have aux : ∃ J j, Derive F J j 0 ∧ Strengthens J H ∧ j ≤ r := by
    clear c a h
    generalize he : 0 = e at d
    induction d with
    | start => exact ⟨F,0,.start,t,Nat.le_refl _⟩
    | ext => contradiction
    | @res H r _ C D i _ c d _ _ ih =>
      obtain ⟨J,j,u,s,b⟩ := ih he
      obtain ⟨X,x,p⟩ := s C c
      obtain ⟨Y,y,q⟩ := s D d
      have lift {K : CNF} (z : J ⊆ K) {E} (e : E ∈ K) (w : Below E (resolve C D i)) :
          Strengthens K (resolve C D i :: H) := by
        intro R a
        rcases List.mem_cons.mp a with rfl | a
        · exact ⟨E,e,w⟩
        obtain ⟨V,v,g⟩ := s R a
        exact ⟨V,z v,g⟩
      by_cases m : X (i,true)
      · by_cases n : Y (i,false)
        · refine ⟨_,_,u.res x y m n,lift (List.subset_cons_of_subset _ (List.Subset.refl _))
            List.mem_cons_self ?_,by omega⟩
          rintro l (⟨a,z⟩ | ⟨a,z⟩)
          · exact Or.inl ⟨p _ a,z⟩
          · exact Or.inr ⟨q _ a,z⟩
        · exact ⟨J,j,u,lift (List.Subset.refl _) y (fun l a =>
            Or.inr ⟨q _ a,by rintro rfl; contradiction⟩),by omega⟩
      · exact ⟨J,j,u,lift (List.Subset.refl _) x (fun l a =>
          Or.inl ⟨p _ a,by rintro rfl; contradiction⟩),by omega⟩
  obtain ⟨J,j,u,s,b⟩ := aux
  obtain ⟨X,x,w⟩ := s C c
  exact ⟨J,j,X,u,x,fun l p => a l (w _ p),by omega⟩

end Beavers.Small
