import Beavers.SharedGate

/-! If proving the shared line twice would cost too much, use the rest
of the proof twice instead. Set z to false and derive x ∨ y, then expand
the shared line once and set z to true to finish the refutation. -/
namespace Beavers.TreeGate
open Classical Reuse

private def restrict (z : Nat) (b : Bool) (A C : Clause) : Clause :=
  fun l => A l ∨ (C l ∧ l.1 ≠ z) ∨ C (z,b)

private def Reach (F : CNF) (C : Clause) (t : Nat) :=
  ∃ J r, Derive F J r 0 ∧ Holds J C ∧ r + fee C ≤ t

variable {F G S : CNF} {x y : Lit} {z : Nat} {b : Bool} {A C D R : Clause} {s t : Nat}
  {w v : Clause → Nat}

private theorem Reach.taut (a : Taut C) : Reach F C 0 :=
  ⟨_,0,.start,Or.inl a,by simp [fee,a]⟩

private theorem Reach.free (a : Holds F C) : Reach F C 1 :=
  ⟨_,0,.start,a,by simpa using fee_le C⟩

private theorem Reach.mono (a : Reach F C s) (sub : ∀ l, C l → D l) (le : s ≤ t) :
    Reach F D t := by
  obtain ⟨J,r,d,h,b⟩ := a
  have := fee_mono sub
  exact ⟨_,_,d,h.mono sub,by omega⟩

private theorem Reach.res (c : Reach F (restrict z b A C) s)
    (d : Reach F (restrict z b A D) t) (i : Nat) :
    Reach F (restrict z b A (resolve C D i)) (s+t) := by
  by_cases eq : i = z
  · subst i
    cases b
    · apply c.mono _ (by omega)
      rintro l (a | ⟨m,n⟩ | q)
      · exact Or.inl a
      · exact Or.inr (Or.inl ⟨Or.inl ⟨m,by rintro rfl; exact n rfl⟩,n⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨q,by simp⟩))
    · apply d.mono _ (by omega)
      rintro l (a | ⟨m,n⟩ | q)
      · exact Or.inl a
      · exact Or.inr (Or.inl ⟨Or.inr ⟨m,by rintro rfl; exact n rfl⟩,n⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨q,by simp⟩))
  obtain ⟨J,j,a,u,hj⟩ := c
  obtain ⟨K,k,g,v,hk⟩ := d
  obtain ⟨L,f,q⟩ := g.weaken a.subset
  have step : ∃ H r, Derive L H r 0 ∧ Holds H (restrict z b A (resolve C D i)) ∧
      r + fee (restrict z b A (resolve C D i)) ≤
        fee (restrict z b A C) + fee (restrict z b A D) := by
    apply weighted_step (i := i) (u.grow f.subset) (v.grow q)
    · rintro l (p | ⟨m,n⟩ | r) ne
      · exact Or.inl p
      · exact Or.inr (Or.inl ⟨Or.inl ⟨m,ne⟩,n⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨r,by simp [Ne.symm eq]⟩))
    · rintro l (p | ⟨m,n⟩ | r) ne
      · exact Or.inl p
      · exact Or.inr (Or.inl ⟨Or.inr ⟨m,ne⟩,n⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨r,by simp [Ne.symm eq]⟩))
  obtain ⟨H,r,d,h,u⟩ := step
  exact ⟨_,_,(a.trans f).trans d,h,by omega⟩

private theorem true_taut (m : C (z,b)) : Taut (restrict z b A C) :=
  ⟨0,Or.inr (Or.inr m),Or.inr (Or.inr m)⟩

private theorem restriction_weight {k} (pr : Prove F empty k)
    (fr : ¬ Uses F z) (u : z ≠ x.1) (t : z ≠ y.1) (sub : F ⊆ G)
    (cases : b = true ∨ A = pair x y) :
    ∃ v, Count F x y z v ∧ Reach G A (v empty) ∧
      ∀ C j, Reach G (restrict z b A C) j → v C ≤ j := by
  have ex (C) : ∃ t, Reach G (restrict z b A C) t := by
    obtain ⟨J,r,D,d,c,a,_⟩ := pr
    obtain ⟨K,h,v⟩ := d.weaken sub
    exact ⟨_,_,_,h,Or.inr ⟨_,v c,fun l p => False.elim (a l p)⟩,Nat.le_refl _⟩
  obtain ⟨v,add,ok⟩ := minimize (fun C => Reach G (restrict z b A C)) ex
    (fun c d => c.res d)
  have zero {i} (m : i = x ∨ i = y) (ne : z ≠ i.1) : v (posGate i z) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply (ok _).2
    apply Reach.taut
    rcases cases with rfl | rfl
    · exact true_taut (by simp [posGate,clause])
    · exact Taut.of_pair (i := i) (Or.inl m)
        (Or.inr (Or.inl ⟨by simp [posGate,clause],Ne.symm ne⟩))
  refine ⟨v,⟨add,?_,zero (Or.inl rfl) u,zero (Or.inr rfl) t⟩,?_,fun C => (ok C).2⟩
  · intro C c
    apply (ok C).2
    apply Reach.free
    exact Or.inr ⟨C,sub c,fun l p => Or.inr (Or.inl
      ⟨p,fun eq => fr ⟨C,c,l.2,by rw [← eq]; exact p⟩⟩)⟩
  · have eq : restrict z b A empty = A := by funext l; simp [restrict,empty]
    rw [← eq]
    exact (ok empty).1

/-- First refute with z false, carrying x ∨ y through the proof. Then use
the shared clause to refute with z true. Each pass skips the two positive
gate clauses. -/
theorem Share.split {k} (pr : Prove F empty k)
    (h : Share S R) (nd : S.Nodup) (sub : S ⊆ gates x y z ++ F)
    (fr : ¬ Uses F z) (u : z ≠ x.1) (t : z ≠ y.1) (neg : R (z,false))
    (a : Count F x y z w) (small : w (negGate x y z) ≤ 1) (p : Sim (base F x y) z R (w R))
    (big : 2 ≤ w R) : Prove F empty (2 * F.length + 1 - w R) := by
  obtain ⟨v,c,⟨J,j,d,xy,hj⟩,ok⟩ := restriction_weight (b := false) pr fr u t
    (List.Subset.refl _) (Or.inr rfl)
  have cost₁ := h.negative nd sub fr u t neg a c small
  have free := ok R 0 (Reach.taut (true_taut neg))
  -- Complementary inputs make the disjunction tautological. In that case
  -- the debit in the middle derivation pays the missing unit of credit.
  have mid : ∃ K r, Derive J K r 0 ∧ Holds K (image x y z empty R) ∧ r+1+(1-fee (pair x y)) ≤ w R := by
    by_cases ta : Taut (image x y z empty R)
    · exact ⟨_,0,.start,Or.inl ta,by omega⟩
    have prem : Holds J (union empty (pair x y)) := xy.mono (fun _ q => Or.inr q)
    obtain ⟨K,r,e,m,le⟩ := p J d.subset empty (fun _ => prem)
    have eq : union empty (pair x y) = pair x y := by funext l; simp [union,empty]
    rw [fee,ite_eq_right ta,debit,ite_eq_left neg] at le
    simp only [base,eq] at le
    exact ⟨_,_,e,m,by omega⟩
  obtain ⟨K,r,e,m,hr⟩ := mid
  obtain ⟨v',c',⟨H,l,f,a',hl⟩,ok'⟩ := restriction_weight (A := empty) pr fr u t
    (d.trans e).subset (Or.inl rfl)
  have cost₂ := h.negative nd sub fr u t neg a c' small
  have low : v' R ≤ 1 := by
    apply ok'
    apply Reach.free
    apply m.mono
    rintro l (p | q | ⟨g,_⟩)
    · exact False.elim p
    · exact Or.inr (Or.inl q)
    · exact Or.inr (Or.inr g)
  rw [fee_empty] at hl
  rcases a' with ⟨_,n,_⟩ | ⟨D,s,b⟩
  · exact False.elim n
  exact ⟨_,_,_,(d.trans e).trans f,s,b,by omega⟩


/-- At most one reuse is possible. Duplicating the cheaper of the
two parts of the proof gives a bound independent of the shared line. -/
theorem one_reuse {F n G r e} (f : Hard F n) (d : Derive F G r e) (a : empty ∈ G)
    (le : r+e < F.length+5) : Prove F empty (F.length + max 4 ((F.length-1)/2)) := by
  rcases ordinary_or_trace f d a le with ⟨J,t,p,c,b⟩ |
      ⟨x,y,z,S,k,fr,u,v,nd,sub,tr,len,hi,pos⟩
  · exact ⟨_,_,_,p,c,fun _ p => p,by omega⟩
  have := tr.bound
  simp only [List.length_cons,List.length_nil] at this
  rcases tr.paid (by simp only [List.length_cons,List.length_nil]; omega) with ht | ⟨R,h⟩
  · exact (transfer f fr u v sub ht).mono (by omega)
  have share : Share S R := by
    intro w j a b
    simpa [total] using h w j a b
  have pr := tree f.unsat (Frame.start f.bound (fun _ => false))
  obtain ⟨w,add,ok⟩ := weight (base F x y) z pr
  have c := count_of_sim fr u v (List.Subset.refl _) add ok
  have small := (ok _).2 1 (Sim.neg u v)
  by_cases neg : R (z,false)
  · by_cases lo : w R ≤ 2 + max 4 ((F.length-1)/2)
    · exact (share.twice pr nd sub fr u v neg c small (fun C => (ok C).1)).mono (by omega)
    exact (share.split pr nd sub fr u v neg c small (ok R).1 (by omega)).mono (by omega)
  exact (share.nonnegative pr nd sub fr u v neg c small (ok R).1).mono (by omega)

/-- On at most ten clauses, a proof of length m+4 or less never benefits
from introductions. This statement concerns every formula separately. -/
theorem through_ten {F n G r e} (f : Hard F n) (d : Derive F G r e) (a : empty ∈ G)
    (le : r+e < F.length+5) (sm : F.length ≤ 10) : Prove F empty (r+e) := by
  by_cases short : r+e < F.length+4
  · exact (ordinary f d a short).mono (by omega)
  exact (one_reuse f d a le).mono (by omega)

end Beavers.TreeGate
