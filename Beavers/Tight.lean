import Beavers.Overhead

/-! At the packing bound there is no room to use a line twice.
Any subadditive weight that is at most one on the inputs must then
be at most the packing size on the empty clause. -/
namespace Beavers
open Classical

def Weight (F : CNF) (w : Clause → Nat) :=
  (∀ C ∈ F, w C ≤ 1) ∧ ∀ C D i, w (resolve C D i) ≤ w C + w D

theorem tight_lower {F G r W w} (pk : Packing F W) (h : Weight F w)
    (hi : W.length < w empty) (d : Derive F G r 0) (a : empty ∈ G) : W.length ≤ r := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨S,sub,l,q,J,t,p,s,b⟩ := replay_weight d [empty] (by simpa) w h.2
  have u := sound (F := S) (k := t) ⟨_,_,_,p,s List.mem_cons_self,by omega⟩
  have := pk.size sub u
  simp only [List.length_cons,List.length_nil] at l q
  have e := q (by omega)
  simp at e
  have bound (T : CNF) (m : T ⊆ F) : (T.map w).sum ≤ T.length := by
    induction T with
    | nil => simp
    | cons C T ih =>
      have := ih (List.cons_subset.mp m).2
      have := h.1 C (List.cons_subset.mp m).1
      rw [List.map_cons,List.sum_cons,List.length_cons]; omega
  have := bound S sub
  omega

/-- A weight obstruction to a read-once proof with one OR introduction. -/
def GateWeight (F : CNF) (k : Nat) :=
  ∀ (x y : Lit) (z : Nat), ¬ Uses F z → z ≠ x.1 → z ≠ y.1 →
    ∃ w, Weight F w ∧ k < w empty ∧ ∀ C ∈ gates x y z, w C = 0

private theorem one_gate {F W G r} {x y : Lit} {z} (pk : Packing F W) (special : GateWeight F W.length)
    (fresh : ¬ Uses F z) (u : z ≠ x.1) (v : z ≠ y.1)
    (d : Derive (gates x y z ++ F) G r 0) (a : empty ∈ G) (l : r ≤ W.length+2) :
    Prove F empty r := by
  obtain ⟨w,h,hi,zero⟩ := special x y z fresh u v
  obtain ⟨S,sub,b,q,J,t,p,s,le⟩ := replay_weight d [empty] (by simpa) w h.2
  have m := s (List.mem_cons_self (a := empty))
  by_cases simple : Prove F empty t
  · exact simple.mono le
  obtain ⟨nd,all⟩ := no_gate p m sub fresh u v simple
  let T := S.filter fun C => decide (C ∈ F)
  let U := S.filter fun C => decide (C ∉ F)
  have gs : gates x y z ⊆ U := by
    intro C c
    refine List.mem_filter.mpr ⟨all c,decide_eq_true ?_⟩
    intro b
    apply fresh
    simp [gates] at c
    rcases c with rfl | rfl | rfl
    · exact ⟨_,b,false,by simp [clause]⟩
    · exact ⟨_,b,true,by simp [clause]⟩
    · exact ⟨_,b,true,by simp [clause]⟩
  have split (L : CNF) : (L.filter (fun C => decide (C ∈ F))).length +
      (L.filter (fun C => decide (C ∉ F))).length = L.length := by
    induction L with
    | nil => rfl
    | cons C L r => by_cases b : C ∈ F <;> simp [b] at r ⊢ <;> omega
  have three : 3 ≤ U.length := nd.length_le_of_subset gs
  have eq : T.length + U.length = S.length := split S
  have unsat : Unsat T := by
    intro a ha
    apply sound (F := S) (k := t) ⟨_,_,_,p,m,by omega⟩ (setVar a z (litVal a x || litVal a y))
    intro C c
    rcases List.mem_append.mp (sub c) with i | i
    · exact sat_gates a u v C i
    · exact sat_set (ha C (by simp [T,c,i])) (fun b t => fresh ⟨C,i,b,t⟩)
  have := pk.size (S := T) (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2) unsat
  simp only [List.length_cons,List.length_nil] at b q
  have e := q (by omega)
  simp at e
  have sum (L : CNF) (m : L ⊆ gates x y z ++ F) :
      (L.map w).sum ≤ (L.filter fun C => decide (C ∈ F)).length := by
    induction L with
    | nil => simp
    | cons C L ih =>
      obtain ⟨c,m⟩ := List.cons_subset.mp m
      have := ih m
      by_cases hit : C ∈ F
      · have := h.1 C hit; simp [hit]; omega
      · simp [hit,zero C ((List.mem_append.mp c).resolve_right hit)]; omega
  have : (S.map w).sum ≤ T.length := sum S sub
  omega

theorem ordinary_or_four {F k W} (p : Refutes F k) (h : Packing F W)
    (gate : GateWeight F W.length) :
    (∃ G r, Derive F G r 0 ∧ empty ∈ G ∧ r ≤ k) ∨ W.length + 4 ≤ k := by
  obtain ⟨G,r,e,d,a,l⟩ := p
  rcases extra h d a with ⟨J,t,f,s,b⟩ | cost
  · exact Or.inl ⟨J,t,f,s,by omega⟩
  by_cases big : W.length+4 ≤ k
  · exact Or.inr big
  have ee : e = 0+1 := by omega
  rw [ee] at d
  obtain ⟨H,j,t,x,y,z,prev,fresh,u,v,last,eq⟩ := last_gate d
  have f : ¬ Uses F z := fun ⟨C,c,b,p⟩ => fresh ⟨C,prev.subset c,b,p⟩
  obtain ⟨M,g,s⟩ := prev.weaken (H := gates x y z ++ F) (List.subset_append_right _ _)
  have inc : gates x y z ++ H ⊆ M :=
    List.append_subset.mpr ⟨List.Subset.trans (List.subset_append_left _ _) g.subset,s⟩
  obtain ⟨N,w,n⟩ := last.weaken inc
  obtain ⟨P,i,C,p,c,b,bound⟩ := one_gate h gate f u v (g.trans w) (n a) (by omega)
  have e : C = empty := funext fun l => propext ⟨b l,False.elim⟩
  exact Or.inl ⟨P,i,p,e ▸ c,by omega⟩

end Beavers
