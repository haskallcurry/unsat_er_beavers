import Beavers.Deficiency

/-! Eliminating a variable with one occurrence of one polarity preserves
minimality, and decreases the clause and variable counts by one each. -/
namespace Beavers.Small
open Classical

private theorem pull_map {f : Clause → Clause} {T X : CNF} (s : T ⊆ X.map f) :
    ∃ U : CNF, U ⊆ X ∧ U.length = T.length ∧ T = U.map f := by
  induction T with
  | nil => exact ⟨[],by simp⟩
  | cons C T ih =>
    obtain ⟨c,m⟩ := List.cons_subset.mp s
    obtain ⟨D,d,rfl⟩ := List.mem_map.mp c
    obtain ⟨V,v,e,rfl⟩ := ih m
    exact ⟨D :: V,List.cons_subset.mpr ⟨d,v⟩,by simp,rfl⟩

private theorem sat_reduced {v D l C} (q : D (flip l)) (u : Sat v D) (w : Sat v C) :
    Sat v (reduce l D C) := by
  by_cases p : C l
  · obtain ⟨i,b⟩ := l
    cases b
    · simpa [reduce,p] using sat_resolve i u w
    · simpa [reduce,p] using sat_resolve i w u
  simpa [reduce,p] using w

theorem Core.elim {F A L l D} (s : Core F A L) (a : l.1 ∈ L)
    (d : D ∈ F) (q : D (flip l)) (few : freq F (flip l) = 1) :
    Core (eliminate l D F) A (L.erase l.1) := by
  have thin : ¬ Repeated F (flip l) := fun r => by have := r.two; omega
  have n : ¬ D l := fun p => (s.live D d).opposite p q
  refine ⟨s.toProblem.elim a d q n thin,?_,?_⟩
  · intro T t u
    obtain ⟨U,sub,e,rfl⟩ := pull_map (X := dropLit F (flip l)) (f := reduce l D) t
    have le : D :: U ⊆ F := List.cons_subset.mpr ⟨d,List.Subset.trans sub drop_sub⟩
    have z : State (D :: U) A := by
      refine ⟨s.valid,fun v bad m => u.cover v bad ?_⟩
      intro C c
      obtain ⟨X,x,rfl⟩ := List.mem_map.mp c
      exact sat_reduced q (m D List.mem_cons_self) (m X (List.mem_cons_of_mem _ x))
    have h := s.minimal _ le z
    have := freq_add F (flip l)
    simp only [List.length_cons,eliminate,List.length_map] at h ⊢
    omega
  · intro j m
    have ne : j ≠ l.1 := by rintro rfl; exact s.nd.not_mem_erase m
    have jm := List.mem_of_mem_erase m
    obtain ⟨b,t⟩ : ∃ b, ¬ D (j,b) := by
      by_cases p : D (j,true)
      · exact ⟨false,(s.live D d).opposite p⟩
      exact ⟨true,p⟩
    obtain ⟨C,c,p⟩ := s.occurs (l := (j,b)) jm
    have h : ¬ C (flip l) := fun u => thin ⟨C,c,D,d,by rintro rfl; contradiction,u,q⟩
    refine ⟨reduce l D C,List.mem_map_of_mem (in_drop.mpr ⟨c,h⟩),b,?_⟩
    by_cases v : C l
    · unfold reduce
      simp only [v,↓reduceIte]
      split
      · exact Or.inl ⟨p,fun eq => ne (Prod.mk.inj eq).1⟩
      · exact Or.inr ⟨p,fun eq => ne (Prod.mk.inj eq).1⟩
    simpa [reduce,v] using p

theorem Core.elim_cost {F A L l k} (s : Core F A L) (a : l.1 ∈ L)
    (few : freq F (flip l) = 1)
    (ih : ∀ G, Core G A (L.erase l.1) → G.length+1 = F.length → Prove G A k) :
    Prove F A (k + freq F l) := by
  obtain ⟨D,d,q⟩ := s.occurs (l := flip l) a
  have h := s.elim a d q few
  have := freq_add F (flip l)
  have e : (eliminate l D F).length+1 = F.length := by
    simp only [eliminate,List.length_map]; omega
  obtain ⟨J,t,C,u,c,b,w⟩ := ih _ h e
  obtain ⟨G,r,p,g,h⟩ := derive_elim (List.Subset.refl F) d q
  obtain ⟨K,y,f⟩ := u.weaken g
  have := freq_add F l
  exact ⟨K,r+t,C,p.trans y,f c,b,by omega⟩

theorem in_larger {G F A k} (p : Prove G A k) (s : G ⊆ F) : Prove F A k :=
  Strengthens.prove (fun C c => ⟨C,s c,fun _ q => q⟩) p

/-- For a fixed upper bound k+1 on the deficiency, the proof cost grows
at most linearly with the number of active variables. At k = n we use a
complete tree. Otherwise a singular elimination costs at most k+1 and
a nonsingular split decreases the deficiency on both sides. -/
theorem Core.linear {F A L k} (s : Core F A L) (dim : k ≤ L.length)
    (len : F.length ≤ L.length + k + 1) :
    Prove F A (2^k * (L.length+1-k) - 1) := by
  induction L using (measure (fun T : List Nat => T.length)).wf.induction generalizing F A k with
  | h L ih =>
    by_cases edge : k = L.length
    · subst k
      obtain ⟨b,u⟩ := s.toProblem.renumber
      apply s.toProblem.pull (List.Subset.refl _)
      simpa using tree u (Frame.start b (fun _ => false))
    obtain ⟨G,g,t,e,w⟩ := s.saturate
    obtain ⟨i,a,h⟩ := g.pivot t (by omega)
    have l := List.length_erase_of_mem a
    have lt : (L.erase i).length < L.length := by omega
    have x := (h true).2
    have y := (h false).2
    apply w.prove
    have sing (b : Bool) (few : freq G (flip (i,b)) = 1) :
        Prove G A (2^k * (L.length+1-k) - 1) := by
      have le : freq G (i,b) ≤ 2^k :=
        Nat.le_trans (show freq G (i,b) ≤ k+1 by cases b <;> omega) Nat.lt_two_pow_self
      have eq : L.length+1-k = ((L.erase i).length+1-k)+1 := by omega
      have pos := Nat.mul_pos (Nat.two_pow_pos k)
        (show 0 < (L.erase i).length+1-k by omega)
      rw [eq,Nat.mul_add,Nat.mul_one]
      apply Prove.mono (k := (2^k * ((L.erase i).length+1-k) - 1) + freq G (i,b)) _ (by omega)
      apply g.elim_cost a few
      intro T z r
      exact ih _ lt z (by omega) (by omega)
    by_cases left : freq G (i,true) = 1
    · exact sing false left
    by_cases right : freq G (i,false) = 1
    · exact sing true right
    have branch (b : Bool) :
        Prove G (add (i,!b) A) (2^(k-1) * ((L.erase i).length+1-(k-1)) - 1) := by
      have := freq_add G (i,b)
      exact in_larger (ih _ lt (h b).1 (by omega) (by cases b <;> omega)) drop_sub
    apply ((branch false).split (branch true)).mono
    have pow : 2^k = 2 * 2^(k-1) := by
      rw [Nat.mul_comm,← Nat.pow_succ,show (k-1).succ = k by omega]
    have eq : (L.erase i).length+1-(k-1) = L.length+1-k := by omega
    rw [eq,pow,Nat.mul_assoc]
    have := Nat.mul_pos (Nat.two_pow_pos (k-1)) (show 0 < L.length+1-k by omega)
    omega

theorem Core.one {F A L} (s : Core F A L) (deficit : F.length = L.length+1) :
    Prove F A L.length := by
  simpa using s.linear (Nat.zero_le _) (by omega)

theorem Core.two {F A L} (s : Core F A L) (deficit : F.length = L.length+2) :
    Prove F A (2*L.length-1) := by
  by_cases pos : 1 ≤ L.length
  · simpa using s.linear pos (by omega)
  obtain ⟨b,u⟩ := s.toProblem.renumber
  apply s.toProblem.pull (List.Subset.refl _)
  simpa [show L.length = 0 by omega] using tree u (Frame.start b (fun _ => false))

end Beavers.Small
