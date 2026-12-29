import Beavers.GateReuse
import Beavers.Number

/-! Eliminate an OR introduction from a tree of resolutions.

A positive occurrence of z is expanded into x ∨ y. A line containing
¬z instead takes a proof of A ∨ x ∨ y as an extra argument, and produces
A disjoined with the other literals. At a resolution on z we can pass the
result of the positive parent directly to the negative parent. Charging
one plus the number of resolutions makes the cost subadditive. -/
namespace Beavers.TreeGate
open Classical

private def pair (x y : Nat) : Clause := fun l => l = (x,true) ∨ l = (y,true)

private def premise (x y : Nat) (A : Clause) : Clause := fun l => A l ∨ pair x y l

private def image (x y z : Nat) (A C : Clause) : Clause :=
  fun l => A l ∨ (C l ∧ l.1 ≠ z) ∨ (C (z,true) ∧ pair x y l)

private def Sim (F : CNF) (x y z : Nat) (C : Clause) (t : Nat) :=
  ∀ G, F ⊆ G → ∀ A : Clause, (C (z,false) → Holds G (premise x y A)) →
    ∃ J r, Derive G J r 0 ∧ Holds J (image x y z A C) ∧ r + 1 ≤ t

variable {F : CNF} {x y z : Nat} {C D : Clause} {s t : Nat}

private theorem Sim.res (c : Sim F x y z C s) (d : Sim F x y z D t) (i : Nat) :
    Sim F x y z (resolve C D i) (s+t) := by
  intro G sub A p
  obtain ⟨H,j,f,u,hj⟩ := c G sub A (fun h => p (Or.inl ⟨h,by simp⟩))
  by_cases eq : i = z
  · subst i
    let B : Clause := fun l => A l ∨ (C l ∧ l.1 ≠ z)
    have h : Holds H (premise x y B) := by
      apply u.mono
      rintro l (a | b | ⟨_,q⟩)
      · exact Or.inl (Or.inl a)
      · exact Or.inl (Or.inr b)
      · exact Or.inr q
    obtain ⟨K,k,g,v,hk⟩ := d H (List.Subset.trans sub f.subset) B (fun _ => h)
    refine ⟨_,_,f.trans g,v.mono ?_,by omega⟩
    rintro l ((a | ⟨b,n⟩) | ⟨b,n⟩ | ⟨b,q⟩)
    · exact Or.inl a
    · exact Or.inr (Or.inl ⟨Or.inl ⟨b,by rintro rfl; exact n rfl⟩,n⟩)
    · exact Or.inr (Or.inl ⟨Or.inr ⟨b,by rintro rfl; exact n rfl⟩,n⟩)
    · exact Or.inr (Or.inr ⟨Or.inr ⟨b,by simp⟩,q⟩)
  obtain ⟨K,k,g,v,hk⟩ := d H (List.Subset.trans sub f.subset) A
    (fun h => (p (Or.inr ⟨h,by simp [Ne.symm eq]⟩)).grow f.subset)
  have step : ∃ J r, Derive K J r 0 ∧ Holds J (image x y z A (resolve C D i)) ∧ r ≤ 1 := by
    apply simulate_step (i := i) (u.grow g.subset) v
    · rintro l (a | ⟨b,n⟩ | ⟨b,q⟩) ne
      · exact Or.inl a
      · exact Or.inr (Or.inl ⟨Or.inl ⟨b,ne⟩,n⟩)
      · exact Or.inr (Or.inr ⟨Or.inl ⟨b,by simp [Ne.symm eq]⟩,q⟩)
    · rintro l (a | ⟨b,n⟩ | ⟨b,q⟩) ne
      · exact Or.inl a
      · exact Or.inr (Or.inl ⟨Or.inr ⟨b,ne⟩,n⟩)
      · exact Or.inr (Or.inr ⟨Or.inr ⟨b,by simp⟩,q⟩)
  obtain ⟨J,r,t,w,le⟩ := step
  exact ⟨_,_,(f.trans g).trans t,w,by omega⟩

private theorem Sim.input (fresh : ¬ Uses F z) (u : z ≠ x) (v : z ≠ y)
    (c : C ∈ gates x y z ++ F) : Sim F x y z C 1 := by
  intro G sub A h
  refine ⟨G,0,.start,?_,by decide⟩
  rcases List.mem_append.mp c with g | f
  · simp [gates] at g
    rcases g with rfl | rfl | rfl
    · apply (h (by simp [clause])).mono
      rintro l (a | rfl | rfl)
      · exact Or.inl a
      · exact Or.inr (Or.inl ⟨by simp [clause],Ne.symm u⟩)
      · exact Or.inr (Or.inl ⟨by simp [clause],Ne.symm v⟩)
    · exact Or.inl ⟨x,by simp [image,pair,clause],by simp [image,clause,Ne.symm u]⟩
    · exact Or.inl ⟨y,by simp [image,pair,clause],by simp [image,clause,Ne.symm v]⟩
  · exact Or.inr ⟨C,sub f,fun l p => Or.inr (Or.inl
      ⟨p,fun eq => fresh ⟨C,f,l.2,by rw [← eq]; exact p⟩⟩)⟩

private theorem Sim.finish (h : Sim F x y z empty t) (le : t ≤ s+1) : Prove F empty s := by
  obtain ⟨J,r,d,a,b⟩ := h F (List.Subset.refl _) empty (fun h => False.elim h)
  have eq : image x y z empty empty = empty := by funext l; simp [image,empty]
  rw [eq] at a
  rcases a with ⟨_,n,_⟩ | ⟨C,c,k⟩
  · exact False.elim n
  exact ⟨_,_,_,d,c,k,by omega⟩

private theorem transfer {n S} (e : Hard F n) (fresh : ¬ Uses F z) (u : z ≠ x) (v : z ≠ y)
    (sub : S ⊆ gates x y z ++ F) (h : Reuse.Transfers [empty] S) :
    Prove F empty (S.length - 1) := by
  have ex (C) : ∃ t, Sim F x y z C t := by
    obtain ⟨J,r,D,d,c,a,_⟩ := tree e.unsat (Frame.start e.bound (fun _ => false))
    refine ⟨r+1,fun G s A _ => ?_⟩
    obtain ⟨K,k,t⟩ := d.weaken s
    exact ⟨_,_,k,Or.inr ⟨_,t c,fun l m => False.elim (a l m)⟩,Nat.le_refl _⟩
  let w (C) := choose (least_exists (ex C))
  have ok (C) : Sim F x y z C (w C) ∧ ∀ j, Sim F x y z C j → w C ≤ j :=
    choose_spec (least_exists (ex C))
  have bound (T : CNF) (s : T ⊆ gates x y z ++ F) : Reuse.total w T ≤ T.length := by
    induction T with
    | nil => exact Nat.le_refl _
    | cons C T ih =>
      obtain ⟨c,m⟩ := List.cons_subset.mp s
      have := (ok C).2 1 (Sim.input fresh u v c)
      have := ih m
      rw [Reuse.cons_total,List.length_cons]
      omega
  have a := h w (fun C D i => (ok _).2 _ ((ok C).1.res (ok D).1 i))
  have b := Nat.le_trans a (bound S sub)
  simp [Reuse.total] at b
  exact (ok empty).1.finish (by omega)

/-- A minimally unsatisfiable input admits no saving from introductions
at total cost at most m+3. Even the number of resolutions need not grow. -/
theorem ordinary {n G r e} (f : Hard F n) (d : Derive F G r e) (a : empty ∈ G)
    (le : r+e < F.length+4) : Prove F empty r := by
  rcases Reuse.ordinary_or_trace f d a (by omega) with ⟨J,t,p,c,b⟩ |
      ⟨x,y,z,S,k,fr,u,v,_,sub,tr,len,hi,pos⟩
  · exact ⟨_,_,_,p,c,fun _ p => p,b⟩
  have := tr.bound
  simp only [List.length_cons,List.length_nil] at this
  have ht := tr.tight (by simp only [List.length_cons,List.length_nil]; omega)
  exact (transfer f fr u v sub ht).mono (by omega)

end Beavers.TreeGate
