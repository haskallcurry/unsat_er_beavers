import Beavers.Tight

/-! Compact weights for bounded clauses. A code has two bits per
variable. A weight table stores one four-bit value per code, low end first. -/
namespace Beavers.Certificate
open Classical

def index (l : Lit) := 2*l.1 + l.2.toNat
def decode (N c : Nat) : Clause := fun l => l.1 < N ∧ c.testBit (index l)

def rank (w c : Nat) := (w >>> (4*c)) % 16

def Admissible (N w : Nat) : Prop :=
  ∀ c ∈ List.range (2^(2*N)), ∀ i ∈ List.range N,
    let a := rank w (c ||| 2^(2*i))
    let b := rank w (c ||| 2^(2*i+1))
    a ≤ rank w c ∧ b ≤ rank w c ∧ rank w c ≤ a+b

instance (N w) : Decidable (Admissible N w) := by unfold Admissible; infer_instance

private theorem anti {N w} (ok : Admissible N w) {c d : Nat} (hc : c < (2^(2*N))) (hd : d < (2^(2*N)))
    (s : ∀ i, i < 2*N → c.testBit i → d.testBit i) : rank w d ≤ rank w c := by
  let f (n : Nat) := c ||| (d % 2^n)
  have aux (n) (hn : n ≤ 2*N) : rank w (f n) ≤ rank w c := by
    induction n with
    | zero => simp [f,Nat.mod_one]
    | succ n ih =>
      have lt : n < 2*N := hn
      have t := ih (by omega)
      by_cases h : d.testBit n
      · have eq : f (n+1) = f n ||| 2^n := by
          apply Nat.eq_of_testBit_eq
          intro j
          simp only [f,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_mod_two_pow]
          by_cases a : n = j
          · subst j; simp [h]
          · have : j < n+1 ↔ j < n := by omega
            simp [this,a]
        have b : f n < 2^(2*N) := Nat.or_lt_two_pow hc
          (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega)))
        have p := ok (f n) (List.mem_range.mpr b) (n/2) (List.mem_range.mpr (by omega))
        rw [eq]
        apply Nat.le_trans _ t
        by_cases even : 2*(n/2) = n
        · simpa only [even] using p.1
        · have e : 2*(n/2)+1 = n := by omega
          simpa only [e] using p.2.1
      · have eq : f (n+1) = f n := by
          apply Nat.eq_of_testBit_eq
          intro j
          simp only [f,Nat.testBit_or,Nat.testBit_mod_two_pow]
          by_cases a : n = j
          · subst j; simp [h]
          · have : j < n+1 ↔ j < n := by omega
            simp [this]
        exact eq.symm ▸ t
  have eq : f (2*N) = d := by
    unfold f
    rw [Nat.mod_eq_of_lt hd]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    by_cases h : i < 2*N
    · by_cases a : c.testBit i
      · simp [a,s i h a]
      · simp [a]
    · have lt := Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt h))
      simp [Nat.testBit_lt_two_pow lt]
  exact eq ▸ aux (2*N) (Nat.le_refl _)

private def Fits (N : Nat) (C : Clause) (c : Nat) := ∀ l, l.1 < N → C l → c.testBit (index l)

noncomputable def weight (N w : Nat) (C : Clause) :=
  ((List.range (2^(2*N))).map fun c => if Fits N C c then rank w c else 0).foldr max 0

private theorem weight_le {N C w k} :
    weight N w C ≤ k ↔ ∀ c ∈ List.range (2^(2*N)), Fits N C c → rank w c ≤ k := by
  unfold weight
  generalize List.range (2^(2*N)) = L
  induction L with
  | nil => simp
  | cons c L ih =>
    by_cases h : Fits N C c <;> simp [h,ih,Nat.max_le]

private theorem at_weight {N C w c} (b : c < (2^(2*N))) (h : Fits N C c) : rank w c ≤ weight N w C :=
  weight_le.mp (Nat.le_refl _) c (List.mem_range.mpr b) h

theorem decoded {N w c} (ok : Admissible N w) (hc : c < (2^(2*N))) : weight N w (decode N c) ≤ rank w c := by
  apply weight_le.mpr
  intro d m a
  apply anti ok hc (List.mem_range.mp m)
  intro j hj p
  have i : j/2 < N := by omega
  by_cases e : j = 2*(j/2)
  · have eq : index (j/2,false) = j := e.symm
    simpa only [eq] using a (j/2,false) i ⟨i,by rw [eq]; exact p⟩
  · have eq : index (j/2,true) = j := by simp [index]; omega
    simpa only [eq] using a (j/2,true) i ⟨i,by rw [eq]; exact p⟩

theorem split_weight {N w} (ok : Admissible N w) (C D i) :
    weight N w (resolve C D i) ≤ weight N w C + weight N w D := by
  apply weight_le.mpr
  intro c m t
  have hc := List.mem_range.mp m
  by_cases h : i < N
  · have x : c ||| 2^(2*i+1) < 2^(2*N) := Nat.or_lt_two_pow hc (Nat.pow_lt_pow_right (by decide) (by omega))
    have y : c ||| 2^(2*i) < 2^(2*N) := Nat.or_lt_two_pow hc (Nat.pow_lt_pow_right (by decide) (by omega))
    have a : Fits N C (c ||| 2^(2*i+1)) := by
      intro l b p
      rw [Nat.testBit_or,Nat.testBit_two_pow]
      by_cases e : l = (i,true)
      · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true (by rw [e]; rfl)))
      · exact Bool.or_eq_true_iff.mpr (Or.inl (t l b (Or.inl ⟨p,e⟩)))
    have d : Fits N D (c ||| 2^(2*i)) := by
      intro l b p
      rw [Nat.testBit_or,Nat.testBit_two_pow]
      by_cases e : l = (i,false)
      · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true (by rw [e]; rfl)))
      · exact Bool.or_eq_true_iff.mpr (Or.inl (t l b (Or.inr ⟨p,e⟩)))
    have := (ok c m i (List.mem_range.mpr h)).2.2
    have := at_weight (w := w) x a
    have := at_weight (w := w) y d
    omega
  · have a : Fits N C c := fun l b p => t l b (Or.inl ⟨p,by rintro rfl; exact h b⟩)
    exact Nat.le_trans (at_weight hc a) (Nat.le_add_right ..)

theorem weight_empty (N w) : rank w 0 ≤ weight N w empty :=
  at_weight (Nat.two_pow_pos _) (by simp [Fits,empty])

end Beavers.Certificate
