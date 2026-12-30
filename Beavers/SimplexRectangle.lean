import Beavers.Simplex

/-! A rectangle in the parity matrix with constant columns has
at most 2^k entries, even if the number of columns is rounded up
to a power of two. Allow complementing rows as well so that the
hypothesis is preserved by deleting a bit. -/
namespace Beavers.Simplex

private def Rect (k : Nat) (A I : List Nat) :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ i ∈ I, ∀ j ∈ I,
    (entry k a i ^^ entry k b i) = (entry k a j ^^ entry k b j)

private def Fits (k : Nat) (A : List Nat) := A.Nodup ∧ ∀ a ∈ A, a < 2^k

private def Uniform (k : Nat) (A : List Nat) := ∀ a ∈ A, ∀ b ∈ A, hi k a = hi k b

variable {A I U V : List Nat} {k : Nat}

private theorem half (k : Nat) (A : List Nat) :
    ∃ U, U.Sublist A ∧ Uniform k U ∧ A.length ≤ U.length * 2 := by
  let f := fun b => fun x => hi k x == b
  have good (b) : Uniform k (A.filter (f b)) := fun a m c n =>
    (beq_iff_eq.mp (List.mem_filter.mp m).2).trans (beq_iff_eq.mp (List.mem_filter.mp n).2).symm
  have len : (A.filter (f true)).length + (A.filter (f false)).length = A.length := by
    clear good
    induction A with
    | nil => rfl
    | cons a A ih =>
      cases h : hi k a <;> simp [f,h] at ih ⊢ <;> omega
  by_cases e : A.length ≤ (A.filter (f true)).length * 2
  · exact ⟨_,List.filter_sublist,good true,e⟩
  exact ⟨_,List.filter_sublist,good false,by omega⟩

private theorem project (h : Fits (k+1) A) {U : List Nat} (s : U.Sublist A)
    (u : Uniform k U) : Fits k (U.map (lo k)) := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (h.1.sublist s)
    intro a b m n ne eq
    apply ne
    calc
      a = put k (hi k a) (lo k a) := (unput _ _).symm
      _ = put k (hi k b) (lo k b) := by rw [u a m b n,eq]
      _ = b := unput _ _
  · intro a m
    obtain ⟨b,n,rfl⟩ := List.mem_map.mp m
    exact lo_lt (h.2 _ (s.subset n))

private theorem cancel : ∀ a b i j x y s t : Bool,
    (a = b ∨ i = j) →
    (((x ^^ (a && i)) ^^ (y ^^ (b && i))) = ((s ^^ (a && j)) ^^ (t ^^ (b && j)))) →
    (x ^^ y) = (s ^^ t) := by decide

private theorem project_rect (r : Rect (k+1) A I) (a : U ⊆ A) (b : V ⊆ I)
    (h : Uniform k U ∨ Uniform k V) : Rect k (U.map (lo k)) (V.map (lo k)) := by
  intro x hx y hy i hi' j hj
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp hx
  obtain ⟨y,n,rfl⟩ := List.mem_map.mp hy
  obtain ⟨i,p,rfl⟩ := List.mem_map.mp hi'
  obtain ⟨j,q,rfl⟩ := List.mem_map.mp hj
  exact cancel (hi k x) (hi k y) (hi k i) (hi k j) _ _ _ _
    (h.imp (fun g => g _ m _ n) (fun g => g _ p _ q)) (r _ (a m) _ (a n) _ (b p) _ (b q))

/-- If two rows project to the same lower bits, the high bit must
be constant across all selected columns. -/
private theorem dichotomy (h : Fits (k+1) A) (r : Rect (k+1) A I) :
    Fits k (A.map (lo k)) ∨ Uniform k I := by
  by_cases inj : ∀ x ∈ A, ∀ y ∈ A, lo k x = lo k y → x = y
  · left
    constructor
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp_of_mem (fun m n ne eq => ne (inj _ m _ n eq)) h.1
    intro x m
    obtain ⟨y,n,rfl⟩ := List.mem_map.mp m
    exact lo_lt (h.2 _ n)
  obtain ⟨x,m,y,n,e,ne⟩ : ∃ x ∈ A, ∃ y ∈ A, lo k x = lo k y ∧ x ≠ y :=
    Classical.byContradiction fun t => inj fun x m y n e =>
      Classical.byContradiction fun ne => t ⟨x,m,y,n,e,ne⟩
  have diff : hi k x ≠ hi k y := by
    intro same
    apply ne
    simpa only [unput] using
      (show put k (hi k x) (lo k x) = put k (hi k y) (lo k y) by rw [same,e])
  right
  intro i p j q
  have g := r x m y n i p j q
  simp only [entry,e] at g
  have aux : ∀ a b i j s t : Bool, a ≠ b →
      ((s ^^ (a && i)) ^^ (s ^^ (b && i))) = ((t ^^ (a && j)) ^^ (t ^^ (b && j))) →
      i = j := by decide
  exact aux _ _ _ _ _ _ diff g

private theorem rectangle (a : Fits k A) (b : Fits k I) (r : Rect k A I) :
    I.length.nextPowerOfTwo * A.length ≤ 2^k := by
  induction k generalizing A I with
  | zero =>
    have small {U} (t : Fits 0 U) : U.length ≤ 1 :=
      t.1.length_le_of_subset (show U ⊆ List.range 1 from fun _ u => List.mem_range.mpr (t.2 _ u))
    exact Nat.mul_le_mul (Nat.nextPowerOfTwo_le (small b) Nat.isPowerOfTwo_one) (small a)
  | succ k ih =>
    rw [Nat.pow_succ]
    rcases dichotomy a r with u | v
    · obtain ⟨V,s,uniform,len⟩ := half k I
      have z := ih u (project b s uniform)
        (project_rect r (List.Subset.refl _) s.subset (Or.inr uniform))
      simp only [List.length_map] at z
      have le := Nat.nextPowerOfTwo_le
        (Nat.le_trans len (Nat.mul_le_mul_right _ (Nat.le_nextPowerOfTwo _)))
        (Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo (Nat.isPowerOfTwo_nextPowerOfTwo _))
      apply Nat.le_trans (Nat.mul_le_mul_right _ le)
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ z
    obtain ⟨U,s,uniform,len⟩ := half k A
    have z := ih (project a s uniform) (project b (List.Sublist.refl _) v)
      (project_rect r s.subset (List.Subset.refl _) (Or.inl uniform))
    simp only [List.length_map] at z
    apply Nat.le_trans (Nat.mul_le_mul_left _ len)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ z

/-- Add column zero to turn a bound on constant parity coordinates
into a bound on the next charge. -/
theorem tariff {F} (h : ∀ a < 2^k, Distance.Common F (point k a) (List.range (width k))) :
    Distance.Tariff F (2^k) (width k) (point k) Nat.nextPowerOfTwo := by
  refine ⟨Nat.two_pow_pos k,h,?_⟩
  intro A I an ind a i same
  let J := 0 :: I.map Nat.succ
  have fits : Fits k J := by
    constructor
    · refine List.nodup_cons.mpr ⟨by simp, List.pairwise_map.mpr ?_⟩
      exact List.Pairwise.imp (fun ne eq => ne (Nat.succ.inj eq)) ind
    intro j m
    rcases List.mem_cons.mp m with rfl | m
    · exact Nat.two_pow_pos k
    obtain ⟨u,n,rfl⟩ := List.mem_map.mp m
    rw [← width_add]; exact Nat.succ_lt_succ (i _ n)
  have r : Rect k A J := by
    intro x m y n
    have eq (j) (u : j ∈ J) : entry k x j = entry k y j := by
      rcases List.mem_cons.mp u with rfl | u
      · simp
      obtain ⟨w,p,rfl⟩ := List.mem_map.mp u
      exact same x m y n w p
    intro w p j q
    rw [eq w p,eq j q,Bool.xor_self,Bool.xor_self]
  simpa [J] using rectangle ⟨an,a⟩ fits r

end Beavers.Simplex
