import Beavers.CoordinateCost

/-! The binary simplex code, with a temporary zero column.
Rows and columns are k-bit strings written as naturals. The entry
is the parity of the bitwise intersection. -/
namespace Beavers.Simplex

def width (k : Nat) := 2^k - 1

theorem width_add (k : Nat) : width k + 1 = 2^k := by
  have := Nat.two_pow_pos k
  unfold width; omega

theorem width_succ (k : Nat) : width (k+1) = 2^k + width k := by
  have := width_add (k+1)
  rw [Nat.pow_succ] at this
  have := width_add k
  omega

def hi (k a : Nat) : Bool := decide (2^k ≤ a)
def lo (k a : Nat) := if a < 2^k then a else a - 2^k
def put (k : Nat) (b : Bool) (a : Nat) := if b then 2^k + a else a

def entry : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k+1, a, i => entry k (lo k a) (lo k i) ^^ (hi k a && hi k i)

def point (k a : Nat) : Assignment := fun i => entry k a (i+1)

variable {a i k : Nat} {b : Bool}

theorem lo_lt (h : a < 2^(k+1)) : lo k a < 2^k := by
  rw [Nat.pow_succ] at h
  unfold lo; split <;> omega

theorem put_lt (b : Bool) (h : a < 2^k) : put k b a < 2^(k+1) := by
  rw [Nat.pow_succ]; cases b <;> simp [put] <;> omega

theorem unput (k a : Nat) : put k (hi k a) (lo k a) = a := by
  simp [put,hi,lo]; split <;> split <;> omega

theorem decompose (h : a < 2^(k+1)) : ∃ t b, t < 2^k ∧ a = put k b t :=
  ⟨_,_,lo_lt h,(unput _ _).symm⟩

theorem lo_put (b : Bool) (h : a < 2^k) : lo k (put k b a) = a := by
  cases b <;> simp [put,lo,h]

theorem hi_put (b : Bool) (h : a < 2^k) : hi k (put k b a) = b := by
  cases b <;> simp [put,hi,h]

theorem entry_put {d : Bool} (h : a < 2^k) (m : i < 2^k) :
    entry (k+1) (put k b a) (put k d i) = (entry k a i ^^ (b && d)) := by
  rw [entry,lo_put _ h,lo_put _ m,hi_put _ h,hi_put _ m]

@[simp] theorem column_zero (k a : Nat) : entry k a 0 = false := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [entry,lo,hi,Nat.two_pow_pos,ih]

theorem left (h : a < 2^k) (m : i < width k) (b : Bool) :
    point (k+1) (put k b a) i = point k a i := by
  have e := entry_put (b := b) (d := false) h (show i+1 < 2^k by rw [← width_add]; omega)
  simpa [point,put] using e

theorem center (h : a < 2^k) (b : Bool) :
    point (k+1) (put k b a) (width k) = b := by
  have e := entry_put (b := b) (d := true) h (Nat.two_pow_pos k)
  simpa [point,width_add,put] using e

theorem right (h : a < 2^k) (m : i < width k) (b : Bool) :
    point (k+1) (put k b a) (2^k+i) = (point k a i ^^ b) := by
  have e := entry_put (b := b) (d := true) h (show i+1 < 2^k by rw [← width_add]; omega)
  simpa [point,put,Nat.add_assoc] using e

/-- Every nonzero column takes both values. -/
theorem onto (h : i < width k) (b : Bool) : ∃ a < 2^k, point k a i = b := by
  induction k generalizing i with
  | zero => simp [width] at h
  | succ k ih =>
    by_cases small : i < width k
    · obtain ⟨a,u,v⟩ := ih small
      exact ⟨_,put_lt false u,(left u small false).trans v⟩
    by_cases eq : i = width k
    · subst i; exact ⟨_,put_lt b (Nat.two_pow_pos k),center (Nat.two_pow_pos k) b⟩
    have := width_add k
    rw [width_succ] at h
    obtain ⟨a,u,v⟩ := ih (i := i-2^k) (by omega)
    refine ⟨_,put_lt false u,?_⟩
    rw [← Nat.add_sub_of_le (show 2^k ≤ i by omega),right u (by omega),v,Bool.xor_false]

theorem separate {c} (u : a < 2^k) (v : c < 2^k) (e : a ≠ c) :
    ∃ i < width k, point k a i ≠ point k c i := by
  induction k generalizing a c with
  | zero => simp at u v; omega
  | succ k ih =>
    obtain ⟨x,b,h,rfl⟩ := decompose u
    obtain ⟨y,d,g,rfl⟩ := decompose v
    rw [width_succ]
    by_cases eq : x = y
    · subst y
      have := Nat.two_pow_pos k
      exact ⟨width k,by omega,by rw [center h,center h]; exact fun p => e (p ▸ rfl)⟩
    obtain ⟨i,m,n⟩ := ih h g eq
    exact ⟨i,by omega,by rwa [left h m,left g m]⟩

end Beavers.Simplex
