import Beavers.GateReuse

/-! A proof with a gate at cost m+5 can merge requests twice. Three
subadditive weights suffice, with each successive weight making every
previously paid clause free. If an earlier gate is used at all, only
one of its clauses can occur. Its fresh literal can be made true. -/
namespace Beavers.Reuse
open Classical

def Spare (F : CNF) (z : Nat) (U : CNF) :=
  ∃ b, ∀ C ∈ U, ∃ i, ¬ Uses F i ∧ i ≠ z ∧ C (i,b)

def ThreeWeights (F G : CNF) :=
  ∀ R T, ∃ w u v, FreeGates F G w ∧ FreeGates F G u ∧ FreeGates F G v ∧
    u R = 0 ∧ v R = 0 ∧ v T = 0 ∧ F.length < w R + u T + v empty

def TwoObstruction (F : CNF) :=
  ∀ (x y : Lit) (z : Nat), ¬ Uses F z → z ≠ x.1 → z ≠ y.1 →
    ∀ U, Spare F z U → ThreeWeights F (gates x y z ++ U)

variable {F G S : CNF}

theorem FreeGates.max {w v} (h : FreeGates F G w) (g : FreeGates F G v) :
    FreeGates F G (fun C => max (w C) (v C)) :=
  ⟨⟨fun C m => Nat.max_le.mpr ⟨h.1.1 _ m,g.1.1 _ m⟩,max_sub h.1.2 g.1.2⟩,
    fun C m => by simp [h.2 C m,g.2 C m]⟩

theorem ThreeWeights.exclude (h : ThreeWeights F G)
    (nd : S.Nodup) (s : S ⊆ G ++ F) (a : Layers [empty] S 2) : False := by
  cases a with
  | transfer t =>
    obtain ⟨w,u,v,p,_,_,e,_,f,l⟩ := h empty empty
    have le := Nat.le_trans (t w p.1.2) (sum_bound nd s p)
    simp [total] at le
    omega
  | share x y =>
    obtain ⟨T,shared⟩ := x
    cases y with
    | transfer t =>
      obtain ⟨w,u,v,p,q,_,e,_,f,l⟩ := h T empty
      have m := p.max q
      have le := Nat.le_trans (t (fun C => max (w C) (u C)) m.1.2) (sum_bound nd s m)
      have := shared w u p.1.2 q.1.2
      simp only [e,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at this le
      omega
    | share b c =>
      obtain ⟨R,first⟩ := b
      obtain ⟨w,u,v,p,q,r,e,f,g,l⟩ := h R T
      have m := q.max r
      have last := p.max m
      have le := Nat.le_trans (c.zero (fun C => max (w C) (max (u C) (v C))) last.1.2) (sum_bound nd s last)
      have one := first w (fun C => max (u C) (v C)) p.1.2 m.1.2
      have two := shared u v q.1.2 r.1.2
      simp only [e,f,g,Nat.max_self,total,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil] at one two le
      omega

private theorem introduced {H j} (d : Derive F H 0 j) {C} (c : C ∈ H) (n : C ∉ F) :
    ∃ i b, ¬ Uses F i ∧ C (i,b) := by
  generalize he : 0 = r at d
  induction d with
  | start => contradiction
  | res => contradiction
  | ext x y z p fresh _ _ ih =>
    rcases List.mem_append.mp c with a | a
    · have h : ¬ Uses F z := fun ⟨D,m,b,t⟩ => fresh ⟨D,p.subset m,b,t⟩
      simp [gates] at a
      rcases a with rfl | rfl | rfl
      · exact ⟨z,false,h,by simp [clause]⟩
      · exact ⟨z,true,h,by simp [clause]⟩
      · exact ⟨z,true,h,by simp [clause]⟩
    exact ih a he

theorem ordinary_of_two {n} (f : Hard F n) (h : TwoObstruction F)
    {r e} (d : Derive F G r e) (a : empty ∈ G) (l : r + e ≤ F.length + 5) :
    ∃ J t, Derive F J t 0 ∧ empty ∈ J ∧ t ≤ r := by
  rcases ordinary_or_last f d a with yes | ⟨H,j,x,y,z,S,k,pr,fr,u,v,nd,s,tr,uniq,sub,le,lt⟩
  · exact yes
  have fresh : ¬ Uses F z := fun ⟨C,c,i,p⟩ => fr ⟨C,pr.subset c,i,p⟩
  have len : (gates x y z ++ F).length = 3 + F.length := by simp [gates]; omega
  have := uniq.length_le_of_subset sub
  have hi := tr.bound
  simp only [List.length_cons,List.length_nil] at hi
  have layers : Layers [empty] S 2 := tr.layers.more (by simp; omega)
  exfalso
  by_cases back : S ⊆ gates x y z ++ F
  · exact (h x y z fresh u v [] ⟨false,by simp⟩).exclude nd (by simpa using back) layers
  obtain ⟨C,c,missing⟩ : ∃ C ∈ S, C ∉ gates x y z ++ F := by
    exact byContradiction fun t => back fun C m => byContradiction fun b => t ⟨C,m,b⟩
  have positive : j > 0 := by
    cases j with
    | zero => cases pr; contradiction
    | succ => omega
  have m := (List.mem_append.mp (s c)).resolve_left fun b => missing (List.mem_append.mpr (.inl b))
  obtain ⟨i,b,free,p⟩ := introduced pr m (fun y => missing (List.mem_append.mpr (.inr y)))
  have ne : i ≠ z := by rintro rfl; exact fr ⟨C,m,b,p⟩
  have spare : Spare F z [C] := ⟨b,by
    intro D d
    obtain rfl := List.mem_singleton.mp d
    exact ⟨i,free,ne,p⟩⟩
  have rest := reverse_subset (List.nodup_cons.mpr ⟨missing,uniq⟩)
    (List.cons_subset.mpr ⟨c,sub⟩) (by rw [List.length_cons]; omega)
  apply (h x y z fresh u v [C] spare).exclude nd _ layers
  intro D t
  have := rest t
  simp only [List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at this ⊢
  exact this.elim (fun q => .inl (.inr q)) (fun q => q.elim (fun r => .inl (.inl r)) .inr)

end Beavers.Reuse
