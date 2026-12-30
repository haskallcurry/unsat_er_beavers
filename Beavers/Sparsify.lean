import Beavers.SplitWidth
import Beavers.SplitDegree

/-! The superlinear lower-bound question for the input literal count
is equivalent to a question about minimally unsatisfiable formulas with
at most three literals per clause and three occurrences per variable. -/
namespace Beavers
open Classical Small

variable {F G : CNF} {n m : Nat}

def WidthDegree3 (n : Nat) (F : CNF) : Prop :=
  (∀ C ∈ F, literalWidth n C ≤ 3) ∧ (∀ i < n, degree F i ≤ 3)

private theorem sum_bound {α} {L : List α} {f : α → Nat} {b}
    (h : ∀ a ∈ L, f a ≤ b) : (L.map f).sum ≤ b * L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have := ih (fun x u => h x (List.mem_cons_of_mem _ u))
    have := h a List.mem_cons_self
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem WidthDegree3.literal_bounds (h : WidthDegree3 n F) :
    literalCount n F ≤ 3*n ∧ literalCount n F ≤ 3*F.length := by
  refine ⟨?_,sum_bound h.1⟩
  rw [literalCount_degrees]
  simpa only [List.length_range] using sum_bound (L := List.range n)
    (f := degree F) (fun i m => h.2 i (List.mem_range.mp m))

namespace Factor

theorem excess_zero (h : WidthDegree3 n F) : excess n F = 0 := by
  have clean {α} {L : List α} {f : α → Nat} (a : ∀ x ∈ L, f x ≤ 3) :
      (L.map fun x => f x - 3).sum = 0 := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      rw [List.map_cons,List.sum_cons,ih (fun u b => a u (List.mem_cons_of_mem _ b))]
      have := a x List.mem_cons_self
      omega
  unfold excess widthExcess degreeExcess
  rw [clean h.1,clean (f := degree F) (fun i m => h.2 i (List.mem_range.mp m))]

theorem next_step (e : Eligible n m F) (h : ¬ WidthDegree3 n F) :
    ∃ G, Step n m F G := by
  by_cases wide : ∃ C ∈ F, 3 < literalWidth n C
  · obtain ⟨C,c,b⟩ := wide
    exact split_width e c b
  by_cases large : ∃ i < n, 3 < degree F i
  · obtain ⟨i,_,b⟩ := large
    exact split_degree e b
  exact False.elim (h ⟨fun C c => Nat.le_of_not_gt fun b => wide ⟨C,c,b⟩,
    fun i a => Nat.le_of_not_gt fun b => large ⟨i,a,b⟩⟩)

/-- Each step costs exactly one new variable, one new clause and two
input literal occurrences. Proof transfer costs at most three steps. -/
theorem normalize (e : Eligible n m F) :
    ∃ G, Eligible (n + excess n F) (m + excess n F) G ∧
      WidthDegree3 (n + excess n F) G ∧
      literalCount (n + excess n F) G = literalCount n F + 2 * excess n F ∧
      ∀ r, Refutes G r → Refutes F (r + 3 * excess n F) := by
  generalize eq : excess n F = t
  induction t generalizing n m F with
  | zero =>
    by_cases q : WidthDegree3 n F
    · exact ⟨F,e,q,rfl,fun _ p => p⟩
    obtain ⟨_,a⟩ := next_step e q
    have := a.decreases; omega
  | succ t ih =>
    have no : ¬ WidthDegree3 n F := fun h => by have := excess_zero h; omega
    obtain ⟨H,a⟩ := next_step e no
    obtain ⟨G,g,w,l,h⟩ := ih a.eligible (by have := a.decreases; omega)
    rw [show n+(t+1) = n+1+t by omega, show m+(t+1) = m+1+t by omega]
    refine ⟨G,g,w,by rw [l,a.count]; omega,?_⟩
    intro r p
    exact (a.transfer _ (h r p)).mono (by omega)

end Factor

theorem Eligible.sparsify (e : Eligible n m F) :
    ∃ t G, t ≤ 2 * literalCount n F ∧ Eligible (n+t) (m+t) G ∧
      WidthDegree3 (n+t) G ∧ literalCount (n+t) G ≤ 5 * literalCount n F ∧
      ∀ r, Refutes G r → Refutes F (r + 6 * literalCount n F) := by
  obtain ⟨G,g,w,l,h⟩ := Factor.normalize e
  have b := Factor.excess_le n F
  exact ⟨_,G,b,g,w,by omega,fun r p => (h r p).mono (by omega)⟩

/-- The lower-bound target. Both dimensions count exactly, and
literalCount counts signed occurrences in the input clauses. -/
def SuperlinearLiterals : Prop :=
  ∀ c : Nat, ∃ n m F, c < n ∧ Eligible n m F ∧
    ∀ r, Refutes F r → c * literalCount n F < r

/-- For any desired factor c, a witness for 5c+6 can be converted
into a bounded-width, bounded-degree witness for c. -/
theorem sparsify_hard {c} (e : Eligible n m F)
    (hard : ∀ r, Refutes F r → (5*c+6) * literalCount n F < r) :
    ∃ t G, Eligible (n+t) (m+t) G ∧ WidthDegree3 (n+t) G ∧
      ∀ r, Refutes G r → c * literalCount (n+t) G < r := by
  obtain ⟨t,G,_,g,w,l,h⟩ := e.sparsify
  refine ⟨t,G,g,w,?_⟩
  intro r p
  have lt := hard _ (h r p)
  rw [Nat.add_mul,Nat.mul_comm 5 c,Nat.mul_assoc c] at lt
  have := Nat.mul_le_mul_left c l
  omega

theorem superlinear_iff_sparse :
    SuperlinearLiterals ↔ ∀ c : Nat, ∃ n m F, c < n ∧ Eligible n m F ∧ WidthDegree3 n F ∧
      ∀ r, Refutes F r → c * literalCount n F < r := by
  constructor
  · intro h c
    obtain ⟨n,m,F,b,e,hard⟩ := h (5*c+6)
    obtain ⟨t,G,g,w,s⟩ := sparsify_hard e hard
    exact ⟨_,_,G,by show c < n+t; omega,g,w,s⟩
  intro h c
  obtain ⟨n,m,F,b,e,_,s⟩ := h c
  exact ⟨n,m,F,b,e,s⟩

/-- Thus the target can be phrased entirely in terms of n. -/
theorem superlinear_iff_sparse_variables :
    SuperlinearLiterals ↔ ∀ c : Nat, ∃ n m F, c < n ∧ Eligible n m F ∧ WidthDegree3 n F ∧
      ∀ r, Refutes F r → c * n < r := by
  rw [superlinear_iff_sparse]
  constructor
  · intro h c
    obtain ⟨n,m,F,b,e,w,s⟩ := h c
    exact ⟨n,m,F,b,e,w,fun r p => Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left c (by have := e.twice_variables; omega)) (s r p)⟩
  intro h c
  obtain ⟨n,m,F,b,e,w,s⟩ := h (c*3)
  refine ⟨n,m,F,by omega,e,w,?_⟩
  intro r p
  have lt := s r p
  rw [Nat.mul_assoc] at lt
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c w.literal_bounds.1) lt

theorem superlinear_iff_sparse_clauses :
    SuperlinearLiterals ↔ ∀ c : Nat, ∃ n m F, c < n ∧ Eligible n m F ∧ WidthDegree3 n F ∧
      ∀ r, Refutes F r → c * m < r := by
  rw [superlinear_iff_sparse]
  constructor
  · intro h c
    obtain ⟨n,m,F,b,e,w,s⟩ := h c
    exact ⟨n,m,F,b,e,w,fun r p => Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left c (e.clauses_le_literals (by omega))) (s r p)⟩
  intro h c
  obtain ⟨n,m,F,b,e,w,s⟩ := h (c*3)
  refine ⟨n,m,F,by omega,e,w,?_⟩
  intro r p
  have lt := s r p
  rw [Nat.mul_assoc,← e.size] at lt
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c w.literal_bounds.2) lt

end Beavers
