import Beavers.TseitinCuts

/-! A bounded-degree multigraph with a linear lower bound on balanced cuts.
A deficient cut with j missing edges has weight 2^j. Choose each next
edge by averaging. This halves the weight on all cuts it crosses and
reduces the total weight by at least 1/32. -/
namespace Beavers.Tseitin
open Classical Averaging
noncomputable section

variable {E : Graph} {n i a b s : Nat} {S V : List Nat} {e : Edge}

private def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | a::V => subsets V ++ (subsets V).map (fun L => a::L)

private theorem subset_count (V) : (subsets V).length = 2^V.length := by
  induction V <;> simp [subsets, *,Nat.pow_succ,Nat.mul_two]

private theorem member : S ∈ subsets V ↔ S.Sublist V := by
  induction V generalizing S with
  | nil => simp [subsets]
  | cons a V ih =>
    rw [subsets,List.mem_append,List.mem_map,List.sublist_cons_iff,ih]
    simp only [show ∀ T, T ∈ subsets V ↔ T.Sublist V from fun T => by
      exact ih (S := T)]
    grind

private def cuts (s) := (subsets (List.range (3*s))).filter
  fun S => decide (s ≤ S.length ∧ S.length ≤ 2*s)

private theorem mem_cuts :
    S ∈ cuts s ↔ S.Sublist (List.range (3*s)) ∧ s ≤ S.length ∧ S.length ≤ 2*s := by
  simp [cuts,member]

private def weight (s : Nat) (E : Graph) (S : List Nat) :=
  if (cut E S).length < s then 2^(s-(cut E S).length) else 0

private def total (s : Nat) (E : Graph) := mass (cuts s) (weight s E)

private theorem initial (s E) : total s E ≤ 2^(4*s) := by
  have t : (cuts s).length ≤ 2^(3*s) := by
    apply Nat.le_trans (List.length_filter_le ..)
    simp [subset_count]
  rw [show 4*s = 3*s+s by omega,Nat.pow_add]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ t)
  apply upper
  intro S _
  unfold weight
  split
  · exact Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  exact Nat.zero_le _

private theorem done (h : total s E = 0) : Expands s E := by
  intro S sub lo hi
  have m := mem_cuts.mpr ⟨sub,lo,hi⟩
  have z : weight s E S = 0 := by
    exact (List.sum_eq_zero_iff_forall_eq_nat.mp h) _ (List.mem_map_of_mem m)
  apply Nat.le_of_not_gt
  intro t
  rw [weight,ite_eq_left t] at z
  exact Nat.ne_of_gt (Nat.two_pow_pos _) z

private theorem saving (s : Nat) (E : Graph) (e : Edge) (S : List Nat) :
    2*weight s (e::E) S + (if Hit E S e then weight s E S else 0) ≤ 2*weight s E S := by
  by_cases a : crosses S e
  · have eq : (cut (e::E) S).length = (cut E S).length+1 := by simp [cut,indices,a]
    have t : 2*weight s (e::E) S ≤ weight s E S := by
      unfold weight
      rw [eq]
      by_cases h : (cut E S).length+1 < s
      · rw [ite_eq_left h,ite_eq_left (show (cut E S).length < s by omega),
          show s - (cut E S).length = (s-((cut E S).length+1))+1 by omega,Nat.pow_succ,
          Nat.mul_comm]
        exact Nat.le_refl _
      rw [ite_eq_right h,Nat.mul_zero]
      exact Nat.zero_le _
    split <;> omega
  have eq : cut (e::E) S = cut E S := by simp [cut,indices,a]
  simp [weight,eq,Hit,a]

private theorem saved (s : Nat) (E : Graph) (e : Edge) :
    2*total s (e::E) + mass ((cuts s).filter fun S => decide (Hit E S e)) (weight s E) ≤
      2*total s E := by
  unfold total
  rw [filtered,← scale,← scale,← plus]
  apply Averaging.le
  intro S _
  simpa only [decide_eq_true_eq] using saving s E e S

structure Stage (s i : Nat) (E : Graph) : Prop where
  valid : Valid (3*s) E
  span : Spans (3*s) E
  degree : ∀ a, (star E a).length ≤ cap
  size : E.length ≤ 3*s+i

private theorem advance (p : 0 < s) (i0 : i < 32*(5*s)) (st : Stage s i E) :
    ∃ G, Stage s (i+1) G ∧ 32*total s G + total s E ≤ 32*total s E := by
  by_cases z : total s E = 0
  · exact ⟨E,⟨st.valid,st.span,st.degree,Nat.le_succ_of_le st.size⟩,by simp [z]⟩
  have many (S) (m : S ∈ cuts s) :=
    many_hits (E := E) (s := s) (by have := st.size; omega)
      (mem_cuts.mp m).1 (mem_cuts.mp m).2.1 (mem_cuts.mp m).2.2
  obtain ⟨e,m,q⟩ := frequent (options_pos p) (weight s E)
    (fun S e => decide (Hit E S e)) many
  change total s E ≤ 16 * _ at q
  have pos : 0 < ((cuts s).filter fun S => decide (Hit E S e)).length := by
    apply Nat.pos_of_ne_zero
    intro no
    rw [List.eq_nil_of_length_eq_zero no,mass_nil,Nat.mul_zero] at q
    omega
  obtain ⟨S,h⟩ := List.exists_mem_of_length_pos pos
  have hit := of_decide_eq_true (List.mem_filter.mp h).2
  refine ⟨e::E,⟨?_,fun a l => List.mem_cons_of_mem _ (st.span a l),?_,?_⟩,?_⟩
  · intro j a
    rcases List.mem_cons.mp a with rfl | a
    · exact legal_hit m hit
    exact st.valid _ a
  · intro a
    rw [star_cons]
    split
    next t =>
      rcases t with rfl | rfl
      · exact hit.2.1
      exact hit.2.2
    exact st.degree a
  · simp only [List.length_cons]; have := st.size; omega
  have := saved s E e
  omega

/-- For every positive s there is a graph on 3s vertices of degree ≤ 1312
with a spanning path and at least s edges directed out of every subset
of between s and 2s vertices. -/
theorem graph (p : 0 < s) : ∃ E, Valid (3*s) E ∧ Spans (3*s) E ∧ Expands s E ∧
    (∀ a, (star E a).length ≤ cap) ∧ E.length ≤ 163*s := by
  let P := fun i u => ∃ E, Stage s i E ∧ total s E = u
  let E := path (3*s-1)
  have st : Stage s 0 E := ⟨path_valid _,path_spans _,
    fun a => Nat.le_trans (path_degree _ a) (by decide),by simp [E]⟩
  have step : ∀ i < 32*(5*s), ∀ u, P i u → ∃ v, P (i+1) v ∧ 32*v+u ≤ 32*u := by
    rintro i h _ ⟨G,t,rfl⟩
    obtain ⟨J,g,l⟩ := advance p h t
    exact ⟨_,⟨J,g,rfl⟩,l⟩
  have start : P 0 (total s E) := ⟨E,st,rfl⟩
  obtain ⟨_,⟨G,g,rfl⟩,l⟩ := halve (by decide : 0 < 32) step start (Nat.le_refl (32*(5*s)))
  have z : total s G = 0 := by
    apply byContradiction
    intro no
    have h := Nat.mul_le_mul_left (2^(5*s)) (by omega : 1 ≤ total s G)
    rw [Nat.mul_one] at h
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 4*s < 5*s)
    have := initial s E
    omega
  exact ⟨G,g.valid,g.span,done z,g.degree,by have := g.size; omega⟩

end
end Beavers.Tseitin
