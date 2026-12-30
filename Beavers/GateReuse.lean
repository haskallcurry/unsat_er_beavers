import Beavers.Reuse
import Beavers.Lower
import Beavers.Tight

/-! A lower bound in the presence of introductions. If the last gate
cannot be eliminated, the proof uses all m inputs and all three gate
clauses. Below m+5 total steps, at most one pair of requests can merge.
Two weights suffice to rule out the possible shared line. -/
namespace Beavers.Reuse
open Classical

def FreeGates (F G : CNF) (w : Clause → Nat) :=
  Weight F w ∧ ∀ C ∈ G, w C = 0

def Obstruction (F : CNF) (m : Nat) :=
  ∀ (x y : Lit) (z : Nat), ¬ Uses F z → z ≠ x.1 → z ≠ y.1 →
    ∀ R, ∃ w v, FreeGates F (gates x y z) w ∧ FreeGates F (gates x y z) v ∧
      v R = 0 ∧ m < w R + v empty

/-- All introductions can be made before any resolutions. -/
private theorem front {F G r e} (d : Derive F G r e) :
    ∃ H, Derive F H 0 e ∧ H ⊆ G ∧ ∃ J, Derive H J r 0 ∧ G ⊆ J := by
  induction d with
  | start => exact ⟨_,.start,List.Subset.refl _,_,.start,List.Subset.refl _⟩
  | res _ c d p q ih =>
    obtain ⟨H,f,s,J,t,b⟩ := ih
    exact ⟨H,f,List.subset_cons_of_subset _ s,_,t.res (b c) (b d) p q,List.cons_subset_cons _ b⟩
  | ext x y z _ fresh u v ih =>
    obtain ⟨H,f,s,J,t,b⟩ := ih
    have h : ¬ Uses H z := fun ⟨C,c,i,p⟩ => fresh ⟨C,s c,i,p⟩
    obtain ⟨M,a,l⟩ := t.weaken (H := gates x y z ++ H) (List.subset_append_right _ _)
    have g := List.subset_append_left (gates x y z) H
    exact ⟨_,f.ext x y z h u v,List.append_subset.mpr
      ⟨List.subset_append_left _ _,List.Subset.trans s (List.subset_append_right _ _)⟩,
      M,a,List.append_subset.mpr ⟨List.Subset.trans g a.subset,List.Subset.trans b l⟩⟩

private theorem extend {F H e C} (d : Derive F H 0 e)
    (a : ∃ v, ∀ D ∈ F, D ≠ C → Sat v D) : ∃ v, ∀ D ∈ H, D ≠ C → Sat v D := by
  generalize he : 0 = r at d
  induction d with
  | start => exact a
  | res => contradiction
  | ext x y z _ fresh u v ih =>
    obtain ⟨b,t⟩ := ih he
    refine ⟨setVar b z (litVal b x || litVal b y),fun D m ne => ?_⟩
    rcases List.mem_append.mp m with g | g
    · exact sat_gates b u v D g
    · exact sat_set (t D g ne) (fun i a => fresh ⟨D,g,i,a⟩)

theorem sum_bound {F G S w} (nd : S.Nodup) (s : S ⊆ G ++ F) (h : FreeGates F G w) :
    total w S ≤ F.length := by
  let T := S.filter fun C => decide (C ∈ F)
  have t : T.Nodup := nd.sublist List.filter_sublist
  have b : T ⊆ F := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  apply Nat.le_trans _ (t.length_le_of_subset b)
  unfold T
  clear t b nd
  induction S with
  | nil => exact Nat.le_refl _
  | cons C S ih =>
    obtain ⟨c,m⟩ := List.cons_subset.mp s
    have := ih m
    by_cases hit : C ∈ F
    · have := h.1.1 C hit; simp [hit]; omega
    · simp [hit,h.2 C ((List.mem_append.mp c).resolve_right hit)]; omega

private theorem obstruct {F S} {x y : Lit} {z r} (h : Obstruction F F.length) (f : ¬ Uses F z)
    (u : z ≠ x.1) (v : z ≠ y.1) (nd : S.Nodup) (s : S ⊆ gates x y z ++ F)
    (tr : Trace [empty] S r) (near : 1 + r ≤ S.length + 1) : False := by
  rcases tr.near near with single | ⟨R,shared⟩
  · obtain ⟨w,j,a,_,zero,lt⟩ := h x y z f u v empty
    have le := Nat.le_trans (single w a.1.2) (sum_bound nd s a)
    simp [total] at le
    omega
  obtain ⟨w,j,a,b,zero,lt⟩ := h x y z f u v R
  have t : FreeGates F (gates x y z) (fun C => max (w C) (j C)) :=
    ⟨⟨fun C m => Nat.max_le.mpr ⟨a.1.1 _ m,b.1.1 _ m⟩,max_sub a.1.2 b.1.2⟩,fun C m => by simp [a.2 C m,b.2 C m]⟩
  have le := Nat.le_trans (shared w j a.1.2 b.1.2 zero) (sum_bound nd s t)
  simp [total] at le
  omega

/-- Move introductions to the front, then discard any dispensable
final gate. The remaining ordinary proof uses every original input and
all three clauses of its last gate. Earlier gates may be used partially. -/
theorem ordinary_or_last {F n} (f : Hard F n)
    {G r e} (d : Derive F G r e) (a : empty ∈ G) :
    (∃ J t, Derive F J t 0 ∧ empty ∈ J ∧ t ≤ r) ∨
    ∃ H j, ∃ x y : Lit, ∃ z S k, Derive F H 0 j ∧ ¬ Uses H z ∧ z ≠ x.1 ∧ z ≠ y.1 ∧
      S.Nodup ∧ S ⊆ gates x y z ++ H ∧ Trace [empty] S k ∧
      (gates x y z ++ F).Nodup ∧ gates x y z ++ F ⊆ S ∧ k ≤ r ∧ j < e := by
  induction e generalizing G r with
  | zero => exact Or.inl ⟨_,_,d,a,Nat.le_refl _⟩
  | succ e ih =>
    obtain ⟨H,d₀,_,K,b,k⟩ := front d
    cases d₀ with
    | @ext H _ _ x y z p fresh u v =>
      obtain ⟨S,nd,s,tr,J,t,g,j,q⟩ := trace b [empty] (by simp) (by simpa using k a)
      have m := j (List.mem_cons_self (a := empty))
      by_cases simple : Prove H empty t
      · obtain ⟨M,i,C,o,c,w,le⟩ := simple
        have eq : C = empty := funext fun l => propext ⟨w l,False.elim⟩
        rcases ih (p.trans o) (eq ▸ c) with ⟨T,k,d',a',t'⟩ |
            ⟨H,j,x,y,z,S,k,pr,fr,u,v,nd,back,tr,uniq,sub,le,lt⟩
        · exact Or.inl ⟨T,k,d',a',by omega⟩
        · exact Or.inr ⟨H,j,x,y,z,S,k,pr,fr,u,v,nd,back,tr,uniq,sub,by omega,by omega⟩
      obtain ⟨distinct,all⟩ := no_gate g m s fresh u v simple
      have fr : ¬ Uses F z := fun ⟨C,c,i,p'⟩ => fresh ⟨C,p.subset c,i,p'⟩
      have used : F ⊆ S := by
        intro C c
        apply byContradiction
        intro missing
        obtain ⟨b,t⟩ := extend (p.ext x y z fresh u v) (f.essential C c)
        exact sound (F := S) (k := r) ⟨_,_,_,g,m,by omega⟩ b (fun D a =>
          t D (s a) (by rintro rfl; contradiction))
      have sub : gates x y z ++ F ⊆ S := List.append_subset.mpr ⟨all,used⟩
      have uniq : (gates x y z ++ F).Nodup := by
        refine List.nodup_append.mpr ⟨distinct,f.distinct,?_⟩
        rintro C c _ m rfl
        apply fr
        simp [gates] at c
        rcases c with rfl | rfl | rfl
        · exact ⟨_,m,false,by simp [clause]⟩
        · exact ⟨_,m,true,by simp [clause]⟩
        · exact ⟨_,m,true,by simp [clause]⟩
      exact Or.inr ⟨H,e,x,y,z,S,r,p,fresh,u,v,nd,s,tr,uniq,sub,Nat.le_refl _,by omega⟩

theorem reverse_subset {U S : CNF} (nd : U.Nodup) (sub : U ⊆ S)
    (le : S.length ≤ U.length) : S ⊆ U := by
  intro C c
  apply byContradiction
  intro no
  have big := (List.nodup_cons.mpr ⟨no,nd⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨c,sub⟩)
  rw [List.length_cons] at big
  omega

/-- Unless all introductions can be discarded, a proof below m+5 steps
uses all inputs and all three clauses of its last essential gate. Its
ordinary part can merge at most one pair of requests. -/
theorem ordinary_or_trace {F n} (f : Hard F n)
    {G r e} (d : Derive F G r e) (a : empty ∈ G) (l : r + e < F.length + 5) :
    (∃ J t, Derive F J t 0 ∧ empty ∈ J ∧ t ≤ r) ∨
    ∃ x y : Lit, ∃ z S k, ¬ Uses F z ∧ z ≠ x.1 ∧ z ≠ y.1 ∧
      S.Nodup ∧ S ⊆ gates x y z ++ F ∧ Trace [empty] S k ∧
      F.length + 3 ≤ S.length ∧ k ≤ r ∧ 1 ≤ e := by
  rcases ordinary_or_last f d a with yes | ⟨H,j,x,y,z,S,k,pr,fr,u,v,nd,s,tr,uniq,sub,le,lt⟩
  · exact Or.inl yes
  have len : (gates x y z ++ F).length = 3 + F.length := by simp [gates]; omega
  have := uniq.length_le_of_subset sub
  have hi := tr.bound
  simp only [List.length_cons,List.length_nil] at hi
  refine Or.inr ⟨x,y,z,S,k,fun ⟨C,c,i,p⟩ => fr ⟨C,pr.subset c,i,p⟩,u,v,nd,?_,tr,
    by omega,le,by omega⟩
  cases j with
  | zero => cases pr; exact s
  | succ j => exact reverse_subset uniq sub (by omega)

/-- Two weights can rule out the one possible reuse. -/
theorem ordinary {F n} (f : Hard F n) (h : Obstruction F F.length)
    {G r e} (d : Derive F G r e) (a : empty ∈ G) (l : r + e < F.length + 5) :
    ∃ J t, Derive F J t 0 ∧ empty ∈ J ∧ t ≤ r := by
  rcases ordinary_or_trace f d a l with yes | ⟨x,y,z,S,k,fr,u,v,nd,back,tr,len,le,pos⟩
  · exact yes
  exact False.elim (obstruct h fr u v nd back tr (by omega))

end Beavers.Reuse
