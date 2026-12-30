import Beavers.TseitinGraph
import Beavers.LocalStrategy

/-! Each edge contributes at each of its two endpoints. The total parity
is always even. Any proper subsystem of the vertex equations can be solved
one boundary edge at a time. This also repairs a balanced subsystem while
preserving fewer than s fixed edge values. -/
namespace Beavers.Tseitin
open Classical
noncomputable section

variable {E : Graph} {n i a b s : Nat} {S V T : List Nat} {v w : Assignment}

def parity (v : Assignment) : List Nat → Bool
  | [] => false
  | i::S => v i ^^ parity v S

theorem parity_congr (h : Agrees S v w) : parity v S = parity w S := by
  induction S with
  | nil => rfl
  | cons i S ih =>
    rw [parity,parity,h i List.mem_cons_self,ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]

private theorem distribute (v w : Assignment) (S : List Nat) :
    parity (fun i => v i ^^ w i) S = (parity v S ^^ parity w S) := by
  induction S with
  | nil => rfl
  | cons i S ih =>
    rw [parity,ih,parity,parity]
    simp only [Bool.xor_assoc, Bool.xor_left_comm]

private theorem zero (S : List Nat) : parity (fun _ => false) S = false := by
  induction S <;> simp [parity, *]

private def spike (i : Nat) (c : Bool) : Assignment := fun j => if j = i then c else false

private theorem spike_value (nd : S.Nodup) (i : Nat) (c : Bool) :
    parity (spike i c) S = if i ∈ S then c else false := by
  induction S with
  | nil => simp [parity]
  | cons j S ih =>
    obtain ⟨miss,t⟩ := List.nodup_cons.mp nd
    rw [parity,ih t]
    by_cases h : j = i
    · subst j; simp [spike,miss]
    simp [spike,h,Ne.symm h]

def charge := spike 0 true
def values (E : Graph) (v : Assignment) : Assignment := fun a => parity v (star E a)

private theorem add_edge (e : Edge) (ne : e.1 ≠ e.2) (E : Graph) (v : Assignment) :
    values (e::E) v = fun j =>
      (spike e.1 (v E.length) j ^^ spike e.2 (v E.length) j) ^^ values E v j := by
  funext j
  by_cases a : j = e.1
  · subst j; simp [values,star,indices,touches,parity,spike,ne]
  by_cases b : j = e.2
  · subst j; simp [values,star,indices,touches,parity,spike,Ne.symm ne]
  simp [values,star,indices,touches,spike,a,b]

theorem even (ok : Valid n E) (v) : parity (values E v) (List.range n) = false := by
  induction E with
  | nil => exact zero _
  | cons e E ih =>
    obtain ⟨a,b,c⟩ := ok e List.mem_cons_self
    have t := ih (fun i m => ok i (List.mem_cons_of_mem _ m))
    rw [add_edge e c,distribute,distribute,spike_value List.nodup_range,
      spike_value List.nodup_range]
    simp [a,b,t]

def Solves (E : Graph) (S : List Nat) (v : Assignment) :=
  ∀ a ∈ S, values E v a = charge a

theorem impossible (ok : Valid n E) (p : 0 < n) (v) : ¬ Solves E (List.range n) v := by
  intro t
  have eq := parity_congr (show Agrees (List.range n) (values E v) charge from t)
  rw [even ok,charge,spike_value List.nodup_range] at eq
  simp [p] at eq

def Solvable (E : Graph) (S T : List Nat) (v : Assignment) :=
  ∃ w, Agrees T v w ∧ Solves E S w

private theorem flip_edge (m : i ∈ star E a) (v) :
    values E (setVar v i (!(v i))) a = !(values E v a) := by
  have eq : setVar v i (!(v i)) = fun j => spike i true j ^^ v j := by
    funext j
    by_cases e : j = i <;> simp [setVar,spike,e]
  unfold values
  rw [eq,distribute,spike_value (show (star E a).Nodup from index_nd _ _)]
  simp [m]

private theorem repair (p : Private E S i) (free : i ∉ T)
    (ih : ∀ a ∈ S, Solvable E (S.erase a) T v) : Solvable E S T v := by
  obtain ⟨a,m,x,u⟩ := p
  obtain ⟨w,h,q⟩ := ih a m
  have other (b) (j : b ∈ S) (ne : b ≠ a) :=
    q b ((List.mem_erase_of_ne ne).mpr j)
  by_cases t : values E w a = charge a
  · refine ⟨w,h,fun b j => ?_⟩
    by_cases ne : b = a
    · exact ne ▸ t
    exact other b j ne
  refine ⟨setVar w i (!(w i)),?_,?_⟩
  · intro j o
    have n : j ≠ i := fun e => free (e ▸ o)
    simpa [setVar,n] using h j o
  intro b j
  by_cases ne : b = a
  · subst b
    rw [flip_edge x,Bool.eq_not_of_ne t,Bool.not_not]
  rw [← other b j ne]
  apply parity_congr
  intro k c
  have nk : k ≠ i := by rintro rfl; exact ne (u b j c).symm
  simp [setVar,nk]

theorem proper (span : Spans n E) (sub : S.Sublist (List.range n)) (lt : S.length < n) :
    Solvable E S [] v := by
  induction S using (measure List.length).wf.induction with
  | h S ih =>
    by_cases h : 0 < S.length
    · obtain ⟨i,x⟩ := boundary span sub.subset h lt
      apply repair x (by simp)
      intro a m
      have dec : (S.erase a).length < S.length := by rw [List.length_erase_of_mem m]; omega
      exact ih _ dec (List.erase_sublist.trans sub) (by omega)
    rw [List.eq_nil_of_length_eq_zero (by omega : S.length = 0)]
    exact ⟨v,fun _ _ => rfl,by simp [Solves]⟩

/-- Every subsystem of at most s equations remains solvable with
the specified values on T. -/
def Good (E : Graph) (s : Nat) (T : List Nat) (v : Assignment) :=
  ∀ S : List Nat, S.Sublist (List.range (3*s)) → S.length ≤ s → Solvable E S T v

theorem Good.down (g : Good E s T v) (sub : V ⊆ T) : Good E s V v := by
  intro S u l
  obtain ⟨w,h,q⟩ := g S u l
  exact ⟨w,fun i m => h _ (sub m),q⟩

private theorem twice (exp : Expands s E) (g : Good E s T v) (lt : T.length < s)
    (sub : S.Sublist (List.range (3*s))) (le : S.length ≤ 2*s) :
    Solvable E S T v := by
  induction S using (measure List.length).wf.induction with
  | h S ih =>
    by_cases small : S.length ≤ s
    · exact g _ sub small
    obtain ⟨i,x,o⟩ := boundary_many exp sub (by omega) le T lt
    apply repair x o
    intro a m
    have dec : (S.erase a).length < S.length := by rw [List.length_erase_of_mem m]; omega
    exact ih _ dec (List.erase_sublist.trans sub) (by omega)

private theorem union {A B : List Nat} (a : A.Sublist (List.range (3*s)))
    (b : B.Sublist (List.range (3*s))) (x : A.length ≤ s) (y : B.length ≤ s) :
    ∃ C : List Nat, C.Sublist (List.range (3*s)) ∧ C.length ≤ 2*s ∧ A ⊆ C ∧ B ⊆ C := by
  let C := (List.range (3*s)).filter (fun i => decide (i ∈ A ∨ i ∈ B))
  have sub : C ⊆ A++B := fun _ h => List.mem_append.mpr (of_decide_eq_true (List.mem_filter.mp h).2)
  have size : C.length ≤ (A++B).length := (List.nodup_range.sublist List.filter_sublist).length_le_of_subset sub
  rw [List.length_append] at size
  exact ⟨C,List.filter_sublist,by omega,
    fun _ m => List.mem_filter.mpr ⟨a.subset m,decide_eq_true (Or.inl m)⟩,
    fun _ m => List.mem_filter.mpr ⟨b.subset m,decide_eq_true (Or.inr m)⟩⟩

theorem Good.extend (g : Good E s T v) (exp : Expands s E) (lt : T.length < s) (i : Nat) :
    ∃ w, Good E s (i::T) w ∧ Agrees T v w := by
  by_cases m : i ∈ T
  · exact ⟨v,g.down (by simp [List.cons_subset,m]),fun _ _ => rfl⟩
  have keep (b) : Agrees T v (setVar v i b) := by
    intro j h
    have ne : j ≠ i := fun e => m (e ▸ h)
    simp [setVar,ne]
  by_cases h : Good E s (i::T) (setVar v i true)
  · exact ⟨_,h,keep true⟩
  obtain ⟨A,a,x,u⟩ : ∃ A : List Nat, A.Sublist (List.range (3*s)) ∧ A.length ≤ s ∧
      ¬ Solvable E A (i::T) (setVar v i true) := by
    apply byContradiction
    exact fun no => h (fun A a l => byContradiction fun t => no ⟨A,a,l,t⟩)
  refine ⟨_,?_,keep false⟩
  intro B b y
  obtain ⟨C,c,l,j,k⟩ := union a b x y
  obtain ⟨w,p,q⟩ := twice exp g lt c l
  have agree : Agrees (i::T) (setVar v i (w i)) w := by
    intro r t
    rcases List.mem_cons.mp t with rfl | t
    · simp [setVar]
    exact ((keep _ _ t).symm.trans (p _ t))
  cases e : w i
  · exact ⟨w,e ▸ agree,fun r t => q r (k t)⟩
  exact False.elim (u ⟨w,e ▸ agree,fun r t => q r (j t)⟩)

theorem Good.local_eq (g : Good E s T v) (p : 0 < s) (h : a < 3*s)
    (sub : star E a ⊆ T) : values E v a = charge a := by
  obtain ⟨w,q,t⟩ := g [a] (List.singleton_sublist.mpr (List.mem_range.mpr h)) p
  exact (parity_congr (S := star E a) (fun i m => q i (sub m))).trans (t a List.mem_cons_self)

def strategy (p : 0 < s) (span : Spans (3*s) E) (exp : Expands s E) : LocalStrategy [] s where
  good := Good E s
  start := ⟨fun _ => false,fun _ u h => proper span u (by omega)⟩
  down h sub := h.down sub
  extend g lt := g.extend exp lt
  safe := by simp

end
end Beavers.Tseitin
