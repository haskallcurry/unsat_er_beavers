import Beavers.SimplexCNF
import Beavers.Resolution

/-! Exact cost for the parity family. At each level, eliminate the
new parity coordinates in each exclusion clause, then combine the
two exclusions that differ only in the newest message bit. The count
matches the lower bound even with unrestricted reuse and free gates. -/
namespace Beavers.Simplex

def cost (k) := Distance.credit Nat.nextPowerOfTwo (width k)

private theorem round {k i : Nat} (a : 2^k < i) (b : i ≤ 2^(k+1)) :
    i.nextPowerOfTwo = 2^(k+1) := by
  refine Nat.nextPowerOfTwo_eq_iff.mpr ⟨b,⟨_,rfl⟩,?_⟩
  rintro _ m ⟨j,rfl⟩
  have lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_lt_of_le a m)
  exact Nat.pow_le_pow_right (by decide) lt

theorem cost_succ (k : Nat) : cost (k+1) = cost k + 2^k * width (k+1) := by
  have aux (t : Nat) (m : t ≤ width k) :
      Distance.credit Nat.nextPowerOfTwo (2^k+t) = cost k + 2^k + t * 2^(k+1) := by
    induction t with
    | zero =>
      have e : (2^k).nextPowerOfTwo = 2^k := Nat.nextPowerOfTwo_eq_self ⟨k,rfl⟩
      simp only [Nat.add_zero,Nat.zero_mul]
      conv => lhs; arg 2; rw [← width_add k]
      rw [Distance.credit,width_add,e]
      rfl
    | succ t ih =>
      have := width_add k
      rw [← Nat.add_assoc,Distance.credit,ih (by omega),
        round (k := k) (by omega) (by rw [Nat.pow_succ]; omega),Nat.succ_mul,Nat.add_assoc]
  unfold cost at *
  rw [width_succ,aux _ (Nat.le_refl _),Nat.pow_succ,← width_add k]
  grind

/-- Written in terms of n = 2^k - 1, the cost is n(2n+1)/3. -/
theorem cost_eq (k : Nat) : 3 * cost k = width k * (2 * width k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cost_succ,width_succ,← width_add k]
    grind

theorem closed (k : Nat) : cost k = width k * (2 * width k + 1) / 3 := by
  rw [← cost_eq,Nat.mul_div_cancel_left _ (by decide)]

private def stage (k a : Nat) (b : Bool) (t : Nat) : Clause := fun l =>
  add (width k,!b) (block k a) l ∨
    ∃ i < t, l = (2^k+i,!(point k a i ^^ b))

variable {F : CNF} {k a r : Nat}

private theorem shorten (a : Nat) (b : Bool) (tests_in : ∀ t ∈ tests (k+1), Test.check t ∈ F)
    {t} (m : t ≤ width k) (p : Prove F (stage k a b t) r) :
    Prove F (add (width k,!b) (block k a)) (r+t) := by
  induction t generalizing r with
  | zero =>
    apply p.enlarge
    rintro l (h|⟨_,lt,_⟩)
    · exact h
    omega
  | succ t ih =>
    have prev : Prove F (stage k a b t) (r+1) := by
      apply Small.split (l := (2^k+t,!(point k a t ^^ b))) (k := r) (j := 0)
      · apply p.enlarge
        rintro l (h|⟨i,u,rfl⟩)
        · exact Or.inr (Or.inl h)
        by_cases eq : i = t
        · subst i; exact Or.inl rfl
        exact Or.inr (Or.inr ⟨i,by omega,rfl⟩)
      · have g := tests_in ⟨k,t,point k a t,b⟩
          (in_tests.mpr ⟨Nat.lt_succ_self k,m⟩)
        apply Prove.leaf g
        intro l w
        simp [Test.check,clause] at w
        rcases w with rfl | rfl | rfl
        · exact Or.inr (Or.inl (Or.inr ⟨m,rfl⟩))
        · exact Or.inr (Or.inl (Or.inl rfl))
        exact Or.inl (by simp [Small.flip])
      omega
    exact (ih (by omega) prev).mono (by omega)

private theorem reduce (h : a < 2^k) (b : Bool)
    (tests_in : ∀ t ∈ tests (k+1), Test.check t ∈ F)
    (p : Prove F (block (k+1) (put k b a)) r) :
    Prove F (add (width k,!b) (block k a)) (r+width k) := by
  apply shorten a b tests_in (Nat.le_refl _)
  apply p.enlarge
  rintro ⟨i,c⟩ ⟨m,e⟩
  change i < width (k+1) at m
  change c = !(point (k+1) (put k b a) i) at e
  subst c
  by_cases small : i < width k
  · exact Or.inl (Or.inr ⟨small,by simp [left h small b]⟩)
  by_cases eq : i = width k
  · subst i; exact Or.inl (Or.inl (by rw [center h]))
  rw [width_succ] at m
  have := width_add k
  have u : i-2^k < width k := by omega
  have q := right h u b
  rw [Nat.add_sub_of_le (by omega)] at q
  exact Or.inr ⟨_,u,by rw [q,Nat.add_sub_of_le (by omega)]⟩

private theorem refute (tests_in : ∀ t ∈ tests k, Test.check t ∈ F)
    (p : ∀ a < 2^k, Prove F (block k a) r) : Prove F empty (2^k*r + cost k) := by
  induction k generalizing r with
  | zero =>
    have eq : block 0 0 = empty := by funext l; simp [block,width,empty]
    have q := p 0 (by decide)
    rw [eq] at q
    exact q.mono (by simp)
  | succ k ih =>
    have q (a) (h : a < 2^k) : Prove F (block k a) (r+width k+(r+width k)+1) :=
      (reduce h false tests_in (p _ (put_lt false h))).split
        (reduce h true tests_in (p _ (put_lt true h)))
    apply (ih (fun t m => tests_in _ (List.mem_append_left _ m)) q).mono
    rw [cost_succ,width_succ,Nat.pow_succ,← width_add k]
    grind

theorem upper (k) : Prove (formula k) empty (cost k) := by
  have h := refute (F := formula k) (r := 0) (k := k)
    (fun _ m => List.mem_append_right _ (List.mem_map_of_mem m))
    (fun a h => Prove.leaf (C := block k a) (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_range.mpr h))) (fun _ => id))
  simpa using h

/-- This lower bound does not charge for extensions at all. -/
theorem resolutions {G r e} (d : Derive (formula k) G r e) (out : empty ∈ G) :
    cost k ≤ r := (tariff (k := k) (fun _ m => common m)).resolutions d out

theorem minimum (k) : Minimum (formula k) (cost k) :=
  ⟨(upper k).finish,fun _ => required⟩

theorem ordinary_minimum (k) : Resolution.Minimum (formula k) (cost k) :=
  ⟨upper k,fun _ p => required p.finish⟩

end Beavers.Simplex

namespace Beavers

theorem B_simplex (k : Nat) : Simplex.cost k ≤ B (Simplex.width k) (Simplex.count k) :=
  (Simplex.minimum k).2 _ ((B_spec _ _).1 _ (Simplex.eligible k))

end Beavers
