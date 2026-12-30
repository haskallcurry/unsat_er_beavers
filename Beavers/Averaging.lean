import Std

/-! Two elementary averaging lemmas. Each item has a weight and is hit
by at least a 1/d fraction of the choices. Some choice hits at least a
1/d fraction of the total weight. Repeating a fixed fractional decrease
d times at least halves the remaining weight. -/
namespace Beavers.Averaging
open Classical

variable {α β : Type} {L : List α} {U : List β} {d : Nat}

def mass (L : List α) (w : α → Nat) := (L.map w).sum

@[simp] theorem mass_nil (w : α → Nat) : mass [] w = 0 := rfl
@[simp] theorem mass_cons (a) (L : List α) (w) : mass (a::L) w = w a + mass L w := rfl

theorem upper {w : α → Nat} {b : Nat} (h : ∀ a ∈ L, w a ≤ b) :
    mass L w ≤ L.length * b := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [mass_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun i m => h i (List.mem_cons_of_mem _ m)))
      (h a List.mem_cons_self)

theorem const (L : List α) (b : Nat) : mass L (fun _ => b) = L.length * b := by
  induction L <;> simp [*,Nat.succ_mul,Nat.add_comm]

theorem scale (L : List α) (w : α → Nat) (k : Nat) :
    mass L (fun a => k * w a) = k * mass L w := by
  induction L <;> simp [*,Nat.mul_add]

theorem plus (L : List α) (w v : α → Nat) :
    mass L (fun a => w a + v a) = mass L w + mass L v := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [mass_cons,ih]; omega

theorem le {w v : α → Nat} (h : ∀ a ∈ L, w a ≤ v a) : mass L w ≤ mass L v := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun i m => h i (List.mem_cons_of_mem _ m)))

theorem lt {w v : α → Nat} (pos : 0 < L.length) (h : ∀ a ∈ L, w a < v a) :
    mass L w < mass L v := by
  cases L with
  | nil => contradiction
  | cons a L =>
    exact Nat.add_lt_add_of_lt_of_le (h _ List.mem_cons_self)
      (le (fun i m => Nat.le_of_lt (h i (List.mem_cons_of_mem _ m))))

theorem swap (L : List α) (U : List β) (w : α → β → Nat) :
    mass L (fun a => mass U (w a)) = mass U (fun b => mass L (fun a => w a b)) := by
  induction L with
  | nil => simp [const]
  | cons a L ih =>
    simp only [mass_cons,ih]
    exact (plus U (w a) (fun b => mass L (fun j => w j b))).symm

theorem filtered (L : List α) (w : α → Nat) (p : α → Bool) :
    mass (L.filter p) w = mass L (fun a => if p a then w a else 0) := by
  induction L with
  | nil => rfl
  | cons a L ih => cases h : p a <;> simp [h,ih]

theorem frequent (pos : 0 < U.length) (w : α → Nat) (hit : α → β → Bool)
    (many : ∀ a ∈ L, U.length ≤ d * (U.filter (hit a)).length) :
    ∃ b ∈ U, mass L w ≤ d * mass (L.filter fun a => hit a b) w := by
  let f := fun (a : α) (b : β) => if hit a b then w a else 0
  have h : mass L (fun a => U.length * w a) ≤ mass L (fun a => d * mass U (f a)) := by
    apply le
    intro a m
    have e : mass U (f a) = (U.filter (hit a)).length * w a := by
      rw [← const,filtered]
    rw [e,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (many _ m)
  rw [scale,scale,swap] at h
  apply byContradiction
  intro no
  have t : mass U (fun b => d * mass L (fun a => f a b)) < mass U (fun _ => mass L w) := by
    apply lt pos
    intro b m
    apply Nat.lt_of_not_ge
    intro ge
    exact no ⟨b,m,by rw [filtered]; exact ge⟩
  rw [scale,const] at t
  omega

theorem frequent_count (pos : 0 < U.length) (hit : α → β → Bool)
    (many : ∀ a ∈ L, U.length ≤ d * (U.filter (hit a)).length) :
    ∃ b ∈ U, L.length ≤ d * (L.filter fun a => hit a b).length := by
  simpa only [const,Nat.mul_one] using frequent pos (fun _ => 1) hit many

variable {P : Nat → Nat → Prop} {N : Nat}

private theorem decrease (pos : 0 < d) (step : ∀ i < N, ∀ a, P i a → ∃ b, P (i+1) b ∧ d*b+a ≤ d*a)
    {i a} (start : P i a) {k} (enough : i+k ≤ N) :
    ∃ b, P (i+k) b ∧ d*b+k*b ≤ d*a := by
  induction k with
  | zero => exact ⟨_,start,by simp⟩
  | succ k ih =>
    obtain ⟨b,h,u⟩ := ih (by omega)
    obtain ⟨c,m,v⟩ := step (i+k) (by omega) b h
    have l : c ≤ b := Nat.le_of_mul_le_mul_left (by omega : d*c ≤ d*b) pos
    have := Nat.mul_le_mul_left k l
    exact ⟨c,m,by rw [Nat.succ_mul]; omega⟩

theorem halve (pos : 0 < d)
    (step : ∀ i < N, ∀ a, P i a → ∃ b, P (i+1) b ∧ d*b+a ≤ d*a)
    {a} (start : P 0 a) {k} (enough : d*k ≤ N) :
    ∃ b, P (d*k) b ∧ 2^k * b ≤ a := by
  induction k with
  | zero => exact ⟨_,by simpa using start,by simp⟩
  | succ k ih =>
    rw [Nat.mul_succ] at enough ⊢
    obtain ⟨b,h,u⟩ := ih (by omega)
    obtain ⟨c,m,v⟩ := decrease pos step h enough
    have l := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_add]; exact v : d*(c+c) ≤ d*b) pos
    refine ⟨c,m,Nat.le_trans ?_ u⟩
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.two_mul]
    exact Nat.mul_le_mul_left _ l

end Beavers.Averaging
