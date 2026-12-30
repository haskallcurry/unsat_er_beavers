import Beavers.GateCost

/-! Eliminate an OR introduction from a tree of resolutions.

A positive occurrence of z is expanded into x ∨ y. A line containing
¬z takes a proof of A ∨ x ∨ y as an extra argument and produces A
disjoined with the other literals. At a resolution on z we can pass
the result of the positive parent directly to the negative parent.

For a shared line we will also use a different argument P. A mode
specifies how to convert A ∨ x ∨ y into A ∨ P, with a credit reserved
at each line containing ¬z. -/
namespace Beavers.TreeGate
open Classical

def pair (x y : Lit) : Clause := fun l => l = x ∨ l = y

def union (A B : Clause) : Clause := fun l => A l ∨ B l

def image (x y : Lit) (z : Nat) (A C : Clause) : Clause :=
  fun l => A l ∨ (C l ∧ l.1 ≠ z) ∨ (C (z,true) ∧ pair x y l)

structure Mode (F : CNF) (x y : Lit) where
  body : Clause
  credit : Clause → Nat
  cap : Nat
  bound : ∀ A, credit A ≤ cap
  convert : ∀ G, F ⊆ G → ∀ A, Holds G (union A (pair x y)) →
    ∃ J r, Derive G J r 0 ∧ Holds J (union A body) ∧
      r ≤ fee (union A (pair x y)) + credit A

variable {F : CNF} {x y : Lit} {z : Nat} {C D : Clause} {s t : Nat}

noncomputable def base (F : CNF) (x y : Lit) : Mode F x y where
  body := pair x y
  credit A := 1 - fee (union A (pair x y))
  cap := 1
  bound _ := Nat.sub_le _ _
  convert G _ _ h := ⟨G,0,.start,h,Nat.zero_le _⟩

noncomputable def debit (M : Mode F x y) (z : Nat) (A C : Clause) :=
  if C (z,false) then M.credit A else 0

def Sim (M : Mode F x y) (z : Nat) (C : Clause) (t : Nat) :=
  ∀ G, F ⊆ G → ∀ A : Clause, (C (z,false) → Holds G (union A M.body)) →
    ∃ J r, Derive G J r 0 ∧ Holds J (image x y z A C) ∧
      r + fee (image x y z A C) + debit M z A C ≤ t

variable {M : Mode F x y}

theorem Sim.res (c : Sim M z C s) (d : Sim M z D t) (i : Nat) :
    Sim M z (resolve C D i) (s+t) := by
  intro G sub A p
  obtain ⟨H,j,f,u,hj⟩ := c G sub A (fun h => p (Or.inl ⟨h,by simp⟩))
  by_cases eq : i = z
  · subst i
    let B : Clause := fun l => A l ∨ (C l ∧ l.1 ≠ z)
    have inc : ∀ l, image x y z A C l → union B (pair x y) l := by
      rintro l (a | b | ⟨_,q⟩)
      · exact Or.inl (Or.inl a)
      · exact Or.inl (Or.inr b)
      · exact Or.inr q
    have mid : ∃ J r, Derive H J r 0 ∧ (D (z,false) → Holds J (union B M.body)) ∧
        r ≤ fee (image x y z A C) + debit M z B D := by
      by_cases neg : D (z,false)
      · obtain ⟨J,r,t,h,le⟩ := M.convert H (List.Subset.trans sub f.subset) B (u.mono inc)
        rw [debit,ite_eq_left neg]
        exact ⟨_,_,t,fun _ => h,Nat.le_trans le (Nat.add_le_add_right (fee_mono inc) _)⟩
      exact ⟨_,0,.start,fun h => False.elim (neg h),Nat.zero_le _⟩
    obtain ⟨J,r,t,h,le⟩ := mid
    obtain ⟨K,k,g,v,hk⟩ := d J (List.Subset.trans sub (f.trans t).subset) B h
    have out : ∀ l, image x y z B D l → image x y z A (resolve C D z) l := by
      rintro l ((a | ⟨b,n⟩) | ⟨b,n⟩ | ⟨b,q⟩)
      · exact Or.inl a
      · exact Or.inr (Or.inl ⟨Or.inl ⟨b,by rintro rfl; exact n rfl⟩,n⟩)
      · exact Or.inr (Or.inl ⟨Or.inr ⟨b,by rintro rfl; exact n rfl⟩,n⟩)
      · exact Or.inr (Or.inr ⟨Or.inr ⟨b,by simp⟩,q⟩)
    have := fee_mono out
    have same : debit M z A (resolve C D z) = debit M z A C := by simp [debit,resolve]
    exact ⟨_,_,(f.trans t).trans g,v.mono out,by omega⟩
  obtain ⟨K,k,g,v,hk⟩ := d H (List.Subset.trans sub f.subset) A
    (fun h => (p (Or.inr ⟨h,by simp [Ne.symm eq]⟩)).grow f.subset)
  have step : ∃ J r, Derive K J r 0 ∧ Holds J (image x y z A (resolve C D i)) ∧
      r + fee (image x y z A (resolve C D i)) ≤ fee (image x y z A C) + fee (image x y z A D) := by
    apply weighted_step (i := i) (u.grow g.subset) v
    · rintro l (a | ⟨b,n⟩ | ⟨b,q⟩) ne
      · exact Or.inl a
      · exact Or.inr (Or.inl ⟨Or.inl ⟨b,ne⟩,n⟩)
      · exact Or.inr (Or.inr ⟨Or.inl ⟨b,by simp [Ne.symm eq]⟩,q⟩)
    · rintro l (a | ⟨b,n⟩ | ⟨b,q⟩) ne
      · exact Or.inl a
      · exact Or.inr (Or.inl ⟨Or.inr ⟨b,ne⟩,n⟩)
      · exact Or.inr (Or.inr ⟨Or.inr ⟨b,by simp⟩,q⟩)
  obtain ⟨J,r,t,w,le⟩ := step
  have deb : debit M z A (resolve C D i) ≤ debit M z A C + debit M z A D := by
    by_cases a : C (z,false) <;> by_cases b : D (z,false) <;>
      simp [debit,resolve,a,b,Ne.symm eq]
  exact ⟨_,_,(f.trans g).trans t,w,by omega⟩

theorem Sim.input {H} (fresh : ¬ Uses H z) (c : C ∈ H) (s : H ⊆ F) : Sim M z C 1 := by
  intro G sub A _
  have no : ¬ C (z,false) := fun h => fresh ⟨C,c,false,h⟩
  refine ⟨G,0,.start,Or.inr ⟨C,sub (s c),?_⟩,by simpa [debit,no] using fee_le (image x y z A C)⟩
  exact fun l p => Or.inr (Or.inl ⟨p,fun eq => fresh ⟨C,c,l.2,by rw [← eq]; exact p⟩⟩)

def negGate (x y : Lit) (z : Nat) : Clause := clause [(z,false),x,y]
def posGate (x : Lit) (z : Nat) : Clause := clause [(z,true),negate x]

theorem Taut.of_pair {A : Clause} {i : Lit} (p : A i) (q : A (negate i)) : Taut A := by
  obtain ⟨i,b⟩ := i
  cases b
  · exact ⟨i,q,p⟩
  exact ⟨i,p,q⟩

theorem Sim.pos {i} (inPair : i = x ∨ i = y) (ne : z ≠ i.1) : Sim M z (posGate i z) 0 := by
  intro G _ A _
  have taut : Taut (image x y z A (posGate i z)) := by
    exact Taut.of_pair (i := i) (Or.inr (Or.inr ⟨by simp [posGate,clause],inPair⟩))
      (Or.inr (Or.inl ⟨by simp [posGate,clause],Ne.symm ne⟩))
  exact ⟨G,0,.start,Or.inl taut,by simp only [fee,ite_eq_left taut]; simp [debit,posGate,clause,negate,ne]⟩

theorem Sim.neg (u : z ≠ x.1) (v : z ≠ y.1) : Sim (base F x y) z (negGate x y z) 1 := by
  intro G _ A h
  have inc : ∀ l, union A (pair x y) l → image x y z A (negGate x y z) l := by
    rintro l (a | rfl | rfl)
    · exact Or.inl a
    · exact Or.inr (Or.inl ⟨by simp [negGate,clause],Ne.symm u⟩)
    · exact Or.inr (Or.inl ⟨by simp [negGate,clause],Ne.symm v⟩)
  refine ⟨G,0,.start,(h (by simp [negGate,clause])).mono inc,?_⟩
  have := fee_mono inc
  have := fee_le (union A (pair x y))
  rw [debit,ite_eq_left (by simp [negGate,clause])]
  simp only [base]
  omega

theorem Sim.finish (h : Sim M z empty t) (le : t ≤ s+1) : Prove F empty s := by
  obtain ⟨J,r,d,a,b⟩ := h F (List.Subset.refl _) empty (fun h => False.elim h)
  have eq : image x y z empty empty = empty := by funext l; simp [image,empty]
  rw [eq] at a b
  rw [fee_empty] at b
  rcases a with ⟨_,n,_⟩ | ⟨C,c,k⟩
  · exact False.elim n
  exact ⟨_,_,_,d,c,k,by omega⟩

theorem weight (M : Mode F x y) (z : Nat) {k} (pr : Prove F empty k) :
    ∃ w, Reuse.Subadditive w ∧ ∀ C, Sim M z C (w C) ∧ ∀ j, Sim M z C j → w C ≤ j := by
  apply minimize (Sim M z) _ (fun c d => c.res d)
  intro C
  obtain ⟨J,r,D,d,c,a,_⟩ := pr
  refine ⟨r+1+M.cap,fun G s A _ => ?_⟩
  obtain ⟨K,k,t⟩ := d.weaken s
  have de : debit M z A C ≤ M.cap := by unfold debit; split; exact M.bound A; omega
  have := fee_le (image x y z A C)
  exact ⟨_,_,k,Or.inr ⟨_,t c,fun l m => False.elim (a l m)⟩,by omega⟩

theorem transfer {n S} (e : Hard F n) (fresh : ¬ Uses F z) (u : z ≠ x.1) (v : z ≠ y.1)
    (sub : S ⊆ gates x y z ++ F) (h : Reuse.Transfers [empty] S) :
    Prove F empty (S.length - 1) := by
  obtain ⟨w,add,ok⟩ := weight (base F x y) z (tree e.unsat (Frame.start e.bound (fun _ => false)))
  have one (C) (m : C ∈ gates x y z ++ F) : w C ≤ 1 := by
    rcases List.mem_append.mp m with g | f
    · simp [gates] at g
      rcases g with rfl | rfl | rfl
      · exact (ok _).2 1 (Sim.neg u v)
      · exact Nat.le_trans ((ok _).2 0 (Sim.pos (Or.inl rfl) u)) (by decide)
      · exact Nat.le_trans ((ok _).2 0 (Sim.pos (Or.inr rfl) v)) (by decide)
    exact (ok _).2 1 (Sim.input fresh f (List.Subset.refl _))
  have bound (T : CNF) (s : T ⊆ gates x y z ++ F) : Reuse.total w T ≤ T.length := by
    induction T with
    | nil => exact Nat.le_refl _
    | cons C T ih =>
      obtain ⟨c,m⟩ := List.cons_subset.mp s
      have := one C c
      have := ih m
      rw [Reuse.cons_total,List.length_cons]
      omega
  have b := Nat.le_trans (h w add) (bound S sub)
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
