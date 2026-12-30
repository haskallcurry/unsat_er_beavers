import Beavers.StrategyCore
import Beavers.Sparsify

/-! Splitting repeated occurrences of a signed literal preserves local
strategies at the same budget. The new name can be answered by querying
the variable of that literal. -/
namespace Beavers.LocalStrategy
open Classical Small Factor

variable {F G H : CNF} {n k m : Nat} {C D : Clause} {x : Lit}

private def alias (x : Lit) (n i : Nat) := if i = n then x.1 else i

private def copy (x : Lit) (n : Nat) (v : Assignment) := setVar v n (litVal v x)

private def replaced (n : Nat) (x : Lit) (C D : Clause) (H : CNF) :=
  add (n,false) (add x empty) :: add (n,true) C :: add (n,true) D :: H

private theorem update (x : Lit) (n i : Nat) (v w : Assignment)
    (h : Agrees [alias x n i] v w) : copy x n v i = copy x n w i := by
  have t := h _ List.mem_cons_self
  by_cases e : i = n <;> simp [alias,e,copy,setVar,litVal] at t ⊢ <;> rw [t]

private def replaceStrategy (s : LocalStrategy F k) (f : Bounded F n)
    (p : F.Perm (add x C :: add x D :: H)) : LocalStrategy (replaced n x C D H) k := by
  have l : x.1 < n := f _ ⟨_,p.symm.subset List.mem_cons_self,x.2,Or.inl rfl⟩
  apply s.encode (fun i => [alias x n i]) (copy x n) (d := 1) (fun _ => Nat.le_refl _)
    (by simp) (update x n)
  intro S v h A m u
  have found (i : Nat) (b : i < n) (t : i ∈ S) : i ∈ S.flatMap (fun j => [alias x n j]) :=
    List.mem_flatMap.mpr ⟨_,t,by simp [alias,Nat.ne_of_lt b]⟩
  have unchanged (a : Lit) (lt : a.1 < n) : copy x n v a.1 = v a.1 := by
    simp [copy,setVar,Nat.ne_of_lt lt]
  have carry (B : Clause) (c : add x B ∈ F) (z : ∀ a, add (n,true) B a → a.1 ∈ S) :
      Sat (copy x n v) (add (n,true) B) := by
    have q : ∀ a, add x B a → a.1 ∈ S.flatMap (fun j => [alias x n j]) := by
      rintro a (rfl | b)
      · exact List.mem_flatMap.mpr ⟨n,z _ (Or.inl rfl),by simp [alias]⟩
      exact found _ (f _ ⟨_,c,a.2,Or.inr b⟩) (z a (Or.inr b))
    obtain ⟨a,(rfl | b),e⟩ := s.safe h _ c q
    · exact ⟨(n,true),Or.inl rfl,by simp [copy,setVar,litVal,e]⟩
    exact ⟨a,Or.inr b,(unchanged a (f _ ⟨_,c,a.2,Or.inr b⟩)).trans e⟩
  rcases List.mem_cons.mp m with rfl | m
  · by_cases e : v x.1 = x.2
    · exact ⟨x,Or.inr (Or.inl rfl),(unchanged x l).trans e⟩
    exact ⟨(n,false),Or.inl rfl,by simp [copy,setVar,litVal,e]⟩
  rcases List.mem_cons.mp m with rfl | m
  · exact carry _ (p.symm.subset List.mem_cons_self) u
  rcases List.mem_cons.mp m with rfl | m
  · exact carry _ (p.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)) u
  have a : A ∈ F := p.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
  have b (j : Lit) (q : A j) : j.1 < n := f _ ⟨_,a,j.2,q⟩
  obtain ⟨j,q,e⟩ := s.safe h _ a (fun j q => found _ (b j q) (u j q))
  exact ⟨j,q,(unchanged _ (b _ q)).trans e⟩

private theorem keeps_width (f : Bounded F n) (p : F.Perm (add x C :: add x D :: H))
    (a : ¬ C x) (b : ¬ D x) (narrow : ∀ C ∈ F, literalWidth n C ≤ 3) :
    ∀ A ∈ replaced n x C D H, literalWidth (n+1) A ≤ 3 := by
  have l : x.1 < n := f _ ⟨_,p.symm.subset List.mem_cons_self,x.2,Or.inl rfl⟩
  have keep (B : Clause) (c : add x B ∈ F) (no : ¬ B x) :
      literalWidth (n+1) (add (n,true) B) ≤ 3 := by
    have u (a : Lit) (m : B a) : a.1 < n := f _ ⟨_,c,a.2,Or.inr m⟩
    rw [width_fresh u,← width_add u l no]
    exact narrow _ c
  intro A h
  rcases List.mem_cons.mp h with rfl | h
  · have u (a : Lit) (m : add x empty a) : a.1 < n := by
      rcases m with rfl | t
      · exact l
      exact False.elim t
    rw [width_fresh u,width_add (C := empty) (fun _ m => False.elim m) l
      (by simp [empty]),width_empty]
    decide
  rcases List.mem_cons.mp h with rfl | h
  · exact keep _ (p.symm.subset List.mem_cons_self) a
  rcases List.mem_cons.mp h with rfl | h
  · exact keep _ (p.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)) b
  have m : A ∈ F := p.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  rw [width_old (f.absent m)]
  exact narrow _ m

/-- A width-three strategy survives reducing every degree to at most three.
The output is still minimally unsatisfiable. -/
theorem sparse (s : LocalStrategy F k) (e : Eligible n m F)
    (narrow : ∀ C ∈ F, literalWidth n C ≤ 3) :
    ∃ G, Eligible (n + excess n F) (m + excess n F) G ∧
      WidthDegree3 (n + excess n F) G ∧ Nonempty (LocalStrategy G k) := by
  generalize eq : excess n F = t
  induction t generalizing n m F with
  | zero =>
    by_cases q : WidthDegree3 n F
    · exact ⟨_,e,q,⟨s⟩⟩
    obtain ⟨_,a⟩ := next_step e q
    have := a.decreases; omega
  | succ t ih =>
    obtain ⟨i,u⟩ : ∃ i, 3 < degree F i := by
      apply byContradiction
      intro no
      have := excess_zero (n := n) (F := F)
        ⟨narrow,fun i _ => Nat.le_of_not_gt (fun b => no ⟨i,b⟩)⟩
      omega
    obtain ⟨x,C,D,H,p,a,b,z⟩ := split_degree_named e u
    rw [show n+(t+1) = n+1+t by omega,show m+(t+1) = m+1+t by omega]
    exact ih (replaceStrategy s e.bound p) z.eligible (keeps_width e.bound p a b narrow)
      (by unfold replaced; have := z.decreases; omega)

end Beavers.LocalStrategy
