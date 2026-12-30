import Beavers.Averaging

/-! Edges have distinct indices, including parallel edges. A cut counts
the edges directed out of a set. Either direction suffices for the parity
argument. The spanning path supplies a boundary edge for small sets. -/
namespace Beavers.Tseitin
open Classical Averaging

abbrev Edge := Nat × Nat
abbrev Graph := List Edge

variable {E : Graph} {n i a b s : Nat} {S : List Nat} {e : Edge}

def Legal (n : Nat) (e : Edge) := e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2
def Valid (n : Nat) (E : Graph) := ∀ e ∈ E, Legal n e

noncomputable def indices (p : Edge → Prop) : Graph → List Nat
  | [] => []
  | e :: E => if p e then E.length :: indices p E else indices p E

def touches (a : Nat) (e : Edge) := a = e.1 ∨ a = e.2
def crosses (S : List Nat) (e : Edge) := e.1 ∈ S ∧ e.2 ∉ S

noncomputable def star (E : Graph) (a : Nat) := indices (touches a) E
noncomputable def cut (E : Graph) (S : List Nat) := indices (crosses S) E

def Private (E : Graph) (S : List Nat) (i : Nat) :=
  ∃ a ∈ S, i ∈ star E a ∧ ∀ b ∈ S, i ∈ star E b → a = b

theorem index_bound {p} (h : i ∈ indices p E) : i < E.length := by
  induction E with
  | nil => simp [indices] at h
  | cons e E ih =>
    rw [indices] at h
    rw [List.length_cons]
    split at h
    · rcases List.mem_cons.mp h with rfl | m
      · omega
      exact Nat.lt_succ_of_lt (ih m)
    exact Nat.lt_succ_of_lt (ih h)

theorem index_nd (p) (E : Graph) : (indices p E).Nodup := by
  induction E with
  | nil => simp [indices]
  | cons e E ih =>
    rw [indices]
    split
    · exact List.nodup_cons.mpr ⟨fun m => Nat.lt_irrefl _ (index_bound m),ih⟩
    exact ih

theorem index_mem (h : e ∈ E) : ∃ i, ∀ q : Edge → Prop, i ∈ indices q E ↔ q e := by
  induction E with
  | nil => contradiction
  | cons a E ih =>
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨E.length,fun q => ?_⟩
      have ne : E.length ∉ indices q E := fun m => Nat.lt_irrefl _ (index_bound m)
      by_cases v : q e <;> simp [indices,v,ne]
    obtain ⟨i,t⟩ := ih h
    have ne : i ≠ E.length := Nat.ne_of_lt (index_bound ((t (fun _ => True)).mpr trivial))
    refine ⟨i,fun q => ?_⟩
    by_cases v : q a <;> simp [indices,v,ne,t]

theorem edge_mem (h : i < E.length) : ∃ e ∈ E, ∀ q : Edge → Prop, i ∈ indices q E ↔ q e := by
  induction E with
  | nil => contradiction
  | cons e E ih =>
    rw [List.length_cons] at h
    by_cases eq : i = E.length
    · subst i
      refine ⟨e,List.mem_cons_self,fun q => ?_⟩
      have ne : E.length ∉ indices q E := fun m => Nat.lt_irrefl _ (index_bound m)
      by_cases v : q e <;> simp [indices,v,ne]
    obtain ⟨a,m,t⟩ := ih (by omega)
    refine ⟨a,List.mem_cons_of_mem _ m,fun q => ?_⟩
    by_cases v : q e <;> simp [indices,v,eq,t]

theorem cut_private (m : i ∈ cut E S) : Private E S i := by
  obtain ⟨e,_,h⟩ := edge_mem (index_bound m)
  obtain ⟨a,b⟩ := (h (crosses S)).mp m
  refine ⟨e.1,a,(h (touches e.1)).mpr (Or.inl rfl),?_⟩
  intro j u t
  rcases (h (touches j)).mp t with rfl | rfl
  · rfl
  contradiction

def Spans (n : Nat) (E : Graph) :=
  ∀ a, a+1 < n → (a,a+1) ∈ E

private theorem adjacent (span : Spans n E) (x : a+1 < n) (m : a ∈ S ↔ a+1 ∉ S) :
    ∃ i, Private E S i := by
  obtain ⟨i,h⟩ := index_mem (span a x)
  refine ⟨i,?_⟩
  by_cases z : a ∈ S
  · exact cut_private ((h (crosses S)).mpr ⟨z,m.mp z⟩)
  have v : a+1 ∈ S := byContradiction fun t => z (m.mpr t)
  refine ⟨a+1,v,(h (touches (a+1))).mpr (Or.inr rfl),?_⟩
  intro j u t
  rcases (h (touches j)).mp t with h | h
  · exact False.elim (z ((show j = a from h) ▸ u))
  exact h.symm

theorem boundary (span : Spans n E) (sub : S ⊆ List.range n)
    (pos : 0 < S.length) (lt : S.length < n) :
    ∃ i, Private E S i := by
  apply byContradiction
  intro no
  have same (a : Nat) (h : a < n) : a ∈ S ↔ 0 ∈ S := by
    induction a with
    | zero => rfl
    | succ a ih =>
      have t := ih (by omega)
      have := fun u => no (adjacent span h u)
      grind
  obtain ⟨a,m⟩ := List.exists_mem_of_length_pos pos
  have z := (same a (List.mem_range.mp (sub m))).mp m
  have v : List.range n ⊆ S := fun i u => (same i (List.mem_range.mp u)).mpr z
  have := List.nodup_range.length_le_of_subset v
  rw [List.length_range] at this
  omega

/-- Enough expansion for the local assignment strategy. -/
def Expands (s : Nat) (E : Graph) :=
  ∀ S : List Nat, S.Sublist (List.range (3*s)) → s ≤ S.length → S.length ≤ 2*s →
    s ≤ (cut E S).length

theorem boundary_many (h : Expands s E) (sub : S.Sublist (List.range (3*s)))
    (lo : s ≤ S.length) (hi : S.length ≤ 2*s) (T : List Nat) (small : T.length < s) :
    ∃ i, Private E S i ∧ i ∉ T := by
  apply byContradiction
  intro no
  have u : cut E S ⊆ T := fun i m => byContradiction fun v => no ⟨i,cut_private m,v⟩
  have : (cut E S).length ≤ T.length := (index_nd _ _).length_le_of_subset u
  have := h S sub lo hi
  omega

def path : Nat → Graph
  | 0 => []
  | k+1 => (k,k+1) :: path k

@[simp] theorem path_length (k) : (path k).length = k := by
  induction k <;> simp [path, *]

theorem path_mem {k} : e ∈ path k ↔ e.1 < k ∧ e.2 = e.1+1 := by
  induction k with
  | zero => simp [path]
  | succ k ih =>
    rw [path,List.mem_cons,ih]
    obtain ⟨a,b⟩ := e
    simp only [Prod.mk.injEq]
    omega

theorem path_valid (n : Nat) : Valid n (path (n-1)) := by
  intro e m
  have := path_mem.mp m
  unfold Legal
  omega

theorem path_spans (n : Nat) : Spans n (path (n-1)) :=
  fun a h => path_mem.mpr ⟨by dsimp; omega,rfl⟩

theorem star_cons (e : Edge) (E : Graph) (a : Nat) :
    (star (e::E) a).length = (star E a).length + (if touches a e then 1 else 0) := by
  by_cases h : touches a e <;> simp [star,indices,h]

theorem path_degree (k a : Nat) : (star (path k) a).length ≤ 2 := by
  suffices (star (path k) a).length ≤ if a < k then 2 else if a = k then 1 else 0 by
    split at this <;> try split at this
    all_goals omega
  induction k with
  | zero => simp [path,star,indices]
  | succ k ih =>
    rw [path,star_cons]
    simp only [touches]
    grind

end Beavers.Tseitin
