import Beavers.TreeGate

/-! Accounting for the unique shared line in a refutation at cost m+4.
For a line containing ¬z, the part proving that line must use the only
input containing ¬z. The rest of the proof can be charged a different
weight, with no bound needed on the weight of that input. -/
namespace Beavers.TreeGate
open Classical Reuse

variable {F S : CNF} {x y z : Nat} {R : Clause} {w v : Clause → Nat}

structure Count (F : CNF) (x y z : Nat) (w : Clause → Nat) : Prop where
  add : Subadditive w
  input : ∀ C ∈ F, w C ≤ 1
  left : w (posGate x z) = 0
  right : w (posGate y z) = 0

def Share (S : CNF) (R : Clause) :=
  ∀ w v, Subadditive w → Subadditive v →
    w R + v empty ≤ total (fun C => max (w C) (v C)) S + 2 * v R

private theorem total_sub (w : Clause → Nat) {T} (nd : S.Nodup) (sub : S ⊆ T) :
    total w S ≤ total w T := by
  induction S generalizing T with
  | nil => exact Nat.zero_le _
  | cons C S ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨m,s⟩ := List.cons_subset.mp sub
    obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp m
    have le := ih nd (T := A ++ B) (by
      intro D d
      have := s d
      have ne : D ≠ C := by rintro rfl; contradiction
      simpa [ne] using this)
    simp only [total,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at le ⊢
    omega

theorem Count.total_le (h : Count F x y z w) (nd : S.Nodup) (sub : S ⊆ gates x y z ++ F) :
    total w S ≤ F.length + w (negGate x y z) := by
  have b (T : CNF) (sub : T ⊆ F) : total w T ≤ T.length := by
    induction T with
    | nil => exact Nat.le_refl _
    | cons C T ih =>
      obtain ⟨c,m⟩ := List.cons_subset.mp sub
      have := h.input C c
      have := ih m
      rw [cons_total,List.length_cons]
      omega
  apply Nat.le_trans (total_sub w nd sub)
  change total w (negGate x y z :: posGate x z :: posGate y z :: F) ≤ _
  simp only [cons_total,h.left,h.right]
  have := b F (List.Subset.refl _)
  omega

theorem Count.max (a : Count F x y z w) (b : Count F x y z v) :
    Count F x y z (fun C => max (w C) (v C)) :=
  ⟨max_sub a.add b.add,fun C c => Nat.max_le.mpr ⟨a.input _ c,b.input _ c⟩,
    by simp [a.left,b.left],by simp [a.right,b.right]⟩

theorem Share.bound (h : Share S R) (nd : S.Nodup) (sub : S ⊆ gates x y z ++ F)
    (a : Count F x y z w) (b : Count F x y z v)
    (small : w (negGate x y z) ≤ 1) (low : v (negGate x y z) ≤ 1) :
    w R + v empty ≤ F.length + 1 + 2 * v R := by
  have le := (a.max b).total_le nd sub
  have := h w v a.add b.add
  omega

/-- Add a surcharge for ¬z to the first weight. The surcharge on the
shared line cancels the one on the negative gate clause. -/
theorem Share.negative (h : Share S R) (nd : S.Nodup) (sub : S ⊆ gates x y z ++ F)
    (fr : ¬ Uses F z) (u : z ≠ x) (t : z ≠ y) (neg : R (z,false))
    (a : Count F x y z w) (b : Count F x y z v) (small : w (negGate x y z) ≤ 1) :
    w R + v empty ≤ F.length + 1 + 2 * v R := by
  let price := v (negGate x y z)
  let W := fun C : Clause => w C + if C (z,false) then price else 0
  have aw : Count F x y z W := by
    refine ⟨?_,?_,?_,?_⟩
    · intro C D i
      have := a.add C D i
      have charge : (if resolve C D i (z,false) then price else 0) ≤
          (if C (z,false) then price else 0) + (if D (z,false) then price else 0) := by
        by_cases c : C (z,false) <;> by_cases d : D (z,false) <;>
          simp [resolve,c,d] <;> split <;> omega
      unfold W
      omega
    · intro C c
      have no : ¬ C (z,false) := fun h => fr ⟨C,c,false,h⟩
      simpa [W,no] using a.input C c
    · have no : ¬ posGate x z (z,false) := by simp [posGate,clause,u]
      simp [W,a.left,no]
    · have no : ¬ posGate y z (z,false) := by simp [posGate,clause,t]
      simp [W,a.right,no]
  have cost := (aw.max b).total_le nd sub
  have le := h W v aw.add b.add
  have first : W R = w R + price := by simp [W,neg]
  have last : W (negGate x y z) = w (negGate x y z) + price := by simp [W,negGate,clause]
  rw [first] at le
  rw [last] at cost
  unfold price at *
  omega

theorem count_of_sim {H} {M : Mode H x y} (fr : ¬ Uses F z) (u : z ≠ x) (v : z ≠ y)
    (sub : F ⊆ H) (add : Subadditive w)
    (ok : ∀ C, Sim M z C (w C) ∧ ∀ j, Sim M z C j → w C ≤ j) :
    Count F x y z w := by
  refine ⟨add,?_,Nat.eq_zero_of_le_zero ((ok _).2 0 (Sim.pos (Or.inl rfl) u)),
    Nat.eq_zero_of_le_zero ((ok _).2 0 (Sim.pos (Or.inr rfl) v))⟩
  exact fun C c => (ok C).2 1 (Sim.input fr c sub)

/-- The shared line has no negative occurrence of z. Derive its expansion
once, then use that clause at each request. -/
theorem Share.nonnegative {k} (pr : Prove F empty k)
    (h : Share S R) (nd : S.Nodup) (sub : S ⊆ gates x y z ++ F)
    (fr : ¬ Uses F z) (u : z ≠ x) (t : z ≠ y) (neg : ¬ R (z,false))
    (a : Count F x y z w) (small : w (negGate x y z) ≤ 1) (p : Sim (base F x y) z R (w R)) :
    Prove F empty (F.length + 1) := by
  obtain ⟨H,j,d,holds,le⟩ := p F (List.Subset.refl _) empty (fun h => False.elim (neg h))
  have complete : Prove H empty k := by
    obtain ⟨G,r,C,g,c,b,m⟩ := pr
    obtain ⟨J,f,s⟩ := g.weaken d.subset
    exact ⟨_,_,_,f,s c,b,m⟩
  obtain ⟨v,add,ok⟩ := weight (base H x y) z complete
  have b := count_of_sim fr u t d.subset add ok
  have used := h.bound nd sub a b small ((ok _).2 _ (Sim.neg u t))
  have low : v R ≤ fee (image x y z empty R) := by
    apply (ok R).2
    intro G s A _
    have inc : ∀ l, image x y z empty R l → image x y z A R l := by
      rintro l (a | b)
      · exact False.elim a
      exact Or.inr b
    exact ⟨_,0,.start,(holds.grow s).mono inc,by simpa [debit,neg] using fee_mono inc⟩
  have := fee_le (image x y z empty R)
  obtain ⟨J,r,C,g,c,m,l⟩ := (ok empty).1.finish (s := v empty-1) (by omega)
  have := (ok empty).1 H (List.Subset.refl _) empty (fun h => False.elim h)
  obtain ⟨_,_,_,_,pos⟩ := this
  have emp : image x y z empty empty = empty := by funext l; simp [image,empty]
  rw [emp,fee_empty] at pos
  exact ⟨_,_,_,d.trans g,c,m,by omega⟩

/-- Use the expanded shared line as the new argument on negative lines.
The credit covers the cost of computing it when the two branches meet. -/
private noncomputable def replay (h : Sim (base F x y) z R s) (neg : R (z,false))
    (big : 2 ≤ s) : Mode F x y where
  body := image x y z empty R
  credit _ := s-2
  cap := s-2
  bound _ := Nat.le_refl _
  convert G sub A p := by
    have eq : union A (image x y z empty R) = image x y z A R := by
      funext l; simp [union,image,empty]
    rw [eq]
    by_cases taut : Taut (image x y z A R)
    · exact ⟨_,0,.start,Or.inl taut,Nat.zero_le _⟩
    obtain ⟨J,r,d,c,b⟩ := h G sub A (fun _ => p)
    have one : fee (image x y z A R) = 1 := by simp [fee,taut]
    rw [one,debit,ite_eq_left neg] at b
    simp only [base] at b
    exact ⟨_,_,d,c,by omega⟩

/-- If the lower part is cheap, run it once for each of the two uses. -/
theorem Share.twice {k} (pr : Prove F empty k)
    (h : Share S R) (nd : S.Nodup) (sub : S ⊆ gates x y z ++ F)
    (fr : ¬ Uses F z) (u : z ≠ x) (t : z ≠ y) (neg : R (z,false))
    (a : Count F x y z w) (small : w (negGate x y z) ≤ 1)
    (p : ∀ C, Sim (base F x y) z C (w C)) :
    Prove F empty (F.length + max 1 (w R - 2)) := by
  by_cases big : 2 ≤ w R
  · obtain ⟨v,add,ok⟩ := weight (replay (p R) neg big) z pr
    have b := count_of_sim fr u t (List.Subset.refl _) add ok
    have used := h.negative nd sub fr u t neg a b small
    have low : v R ≤ w R - 1 := by
      apply (ok R).2
      intro G _ A holds
      have inc : ∀ l, union A (image x y z empty R) l → image x y z A R l := by
        intro l; simp [union,image,empty]
      refine ⟨_,0,.start,(holds neg).mono inc,?_⟩
      rw [debit,ite_eq_left neg]
      simp only [replay]
      have := fee_le (image x y z A R)
      omega
    exact (ok empty).1.finish (by omega)
  have := h.bound nd sub a a small small
  exact (p empty).finish (by omega)

end Beavers.TreeGate
