import Beavers.StrategyWidth
import Beavers.Averaging
import Beavers.Literals
import Beavers.GateElimination

/-! A counting form of Ben-Sasson and Wigderson's size-width argument.
While there is enough budget, choose a sign attainable in many wide proof
clauses. Pinning it causes all these clauses to stop counting. Every sign
still attainable after pinning was also attainable before. -/
namespace Beavers.LocalStrategy
open Classical

variable {F G : CNF} {k n b r d t : Nat} {C : Clause} {l : Lit}

private theorem fewer {α} (L : List α) {p q : α → Bool} (h : ∀ a, p a → q a) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases x : p a
    · cases y : q a <;> simp [x,y] <;> omega
    · simp [x,h a x,ih]

private theorem live_le (s : LocalStrategy F k) (n C) :
    (s.live n C).length ≤ literalWidth n C :=
  fewer (signs n) (p := fun l => decide (C l ∧ s.Can l)) (q := fun l => decide (C l))
    (fun _ m => decide_eq_true (of_decide_eq_true m).1)

private theorem before {s : LocalStrategy F (k+1)} {p : s.Can l}
    (h : (s.pin l p).Wide n b C) : s.Wide n b C := by
  refine ⟨Nat.le_trans h.1 ?_,fun a m => pin_can (h.2 a m)⟩
  apply fewer
  intro a m
  obtain ⟨c,g⟩ := of_decide_eq_true m
  exact decide_eq_true ⟨c,pin_can g⟩

private noncomputable def big (s : LocalStrategy F k) (n b : Nat) (G : CNF) :=
  G.filter fun C => decide (s.Wide n b C)

private theorem member {s : LocalStrategy F k} :
    C ∈ s.big n b G ↔ C ∈ G ∧ s.Wide n b C := by simp [big]

private theorem lose (s : LocalStrategy F (k+1)) (l : Lit) (p : s.Can l) (G : CNF) (n b) :
    ((s.pin l p).big n b G).length +
      ((s.big n b G).filter fun C => decide (C l ∧ s.Can l)).length ≤
        (s.big n b G).length := by
  induction G with
  | nil => simp [big]
  | cons C G ih =>
    by_cases h : (s.pin l p).Wide n b C
    · have off : ¬ C l := fun m => s.pin_fixed l p (h.2 l m)
      simp [big,h,before h,off] at ih ⊢
      omega
    by_cases a : s.Wide n b C
    · by_cases c : C l <;> simp [big,h,a,c,p] at ih ⊢ <;> omega
    simpa [big,h,a] using ih

private theorem next (s : LocalStrategy F (k+1)) (pos : 0 < n) (freq : 2*n ≤ d*b)
    (many : 0 < (s.big n b G).length) :
    ∃ q : LocalStrategy F k, d*(q.big n b G).length + (s.big n b G).length ≤
      d*(s.big n b G).length := by
  let hit := fun (C : Clause) (l : Lit) => decide (C l ∧ s.Can l)
  have size : 0 < (signs n).length := by simp [pos]
  have cover (C) (m : C ∈ s.big n b G) :
      (signs n).length ≤ d * ((signs n).filter (hit C)).length := by
    rw [signs_length]
    exact Nat.le_trans freq (Nat.mul_le_mul_left d (member.mp m).2.1)
  obtain ⟨l,_,u⟩ := Averaging.frequent_count size hit cover
  obtain ⟨C,c⟩ := List.exists_mem_of_length_pos (l := (s.big n b G).filter fun C => hit C l)
    (Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le many u))
  have p := (of_decide_eq_true (List.mem_filter.mp c).2).2
  have v := Nat.mul_le_mul_left d (s.lose l p G n b)
  rw [Nat.mul_add] at v
  exact ⟨s.pin l p,Nat.le_trans (Nat.add_le_add_left u _) v⟩

private theorem initial (s : LocalStrategy F k) (small : ∀ C ∈ F, literalWidth n C < b)
    (a : Derive F G r 0) : (s.big n b G).length ≤ r := by
  generalize he : 0 = e at a
  induction a with
  | start =>
    by_cases p : 0 < (s.big n b F).length
    · obtain ⟨C,c⟩ := List.exists_mem_of_length_pos p
      obtain ⟨m,h⟩ := member.mp c
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans h.1 (s.live_le n C)) (small C m))
    omega
  | ext => contradiction
  | @res K _ _ C D i _ _ _ _ _ ih =>
    have v := ih he
    by_cases g : s.Wide n b (resolve C D i) <;> simp [big,g] at v ⊢ <;> omega

/-- After every d choices the number of counted lines has at least halved,
but at least one must survive. Initial clauses are free in this bound. -/
theorem size (s : LocalStrategy F k) (f : Bounded F n) (pos : 0 < n)
    (small : ∀ C ∈ F, literalWidth n C < b) (freq : 2*n ≤ d*b) (budget : b + d*t ≤ k)
    (a : Derive F G r 0) (p : empty ∈ G) : 2^t ≤ r := by
  have dp : 0 < d := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (by omega : 0 < 2*n) freq)
  have bp : 0 < b := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (by omega : 0 < 2*n) freq)
  have nar : Narrow F b := by
    intro C c
    obtain ⟨L,_,_,e,l⟩ := literalWidth_list (n := n) (C := C) (fun l h => f _ ⟨C,c,l.2,h⟩)
    refine ⟨L.map Prod.fst,?_,?_⟩
    · rw [List.length_map,l]; exact Nat.le_of_lt (small C c)
    exact fun l m => List.mem_map.mpr ⟨l,by rw [e] at m; exact m,rfl⟩
  let P := fun i u => ∃ j, ∃ q : LocalStrategy F j, j+i = k ∧ (q.big n b G).length = u
  have nonzero (i u) (len : i ≤ d*t) (h : P i u) : 0 < u := by
    obtain ⟨j,q,eq,rfl⟩ := h
    obtain ⟨C,c,m⟩ := q.wide (by omega) (by omega : b ≤ j) f (nar.mono (by omega)) a p
    exact List.length_pos_of_mem (member.mpr ⟨c,m⟩)
  have step : ∀ i < d*t, ∀ u, P i u → ∃ v, P (i+1) v ∧ d*v+u ≤ d*u := by
    intro i l u h
    have nz := nonzero i u (by omega) h
    obtain ⟨j,q,eq,rfl⟩ := h
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨w,z⟩ := q.next pos freq nz
      exact ⟨_,⟨j,w,by omega,rfl⟩,z⟩
  have start : P 0 (s.big n b G).length := ⟨k,s,rfl,rfl⟩
  obtain ⟨v,h,l⟩ := Averaging.halve dp step start (Nat.le_refl (d*t))
  have u := Nat.mul_le_mul_left (2^t) (show 1 ≤ v from nonzero _ _ (Nat.le_refl _) h)
  rw [Nat.mul_one] at u
  exact Nat.le_trans u (Nat.le_trans l (s.initial small a))

/-- A tradeoff for signed ER, with both counters measured on the given
proof, even if it interleaves extension and resolution steps. -/
theorem tradeoff {e} (s : LocalStrategy F k) (f : Bounded F n) (pos : 0 < n)
    (small : ∀ C ∈ F, literalWidth n C < b) (freq : 2*n ≤ d*b) (budget : b + d*t ≤ k)
    (a : Derive F G r e) (p : empty ∈ G) : 2^(t+e) ≤ 3^e*r := by
  obtain ⟨u,h,l⟩ := Eliminate.all a p
  obtain ⟨J,j,c,m,q⟩ := Resolution.refutes_iff.mp h
  rw [Nat.add_comm,Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (s.size f pos small freq budget c m) q)) l

end Beavers.LocalStrategy
