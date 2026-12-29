import Beavers.ExactCycle

/-! Put a directed implication cycle on each of two disjoint sets of
variables. Each cycle must be constant. Four full-width clauses exclude
the four possible assignments separately. -/
namespace Beavers.TwinCycle
open Distance

abbrev Word := Bool × Bool
def corners : List Word := [(false,false),(true,true),(false,true),(true,false)]
def point (k : Nat) (w : Word) : Assignment := fun i => if i < k then w.1 else w.2
def block (n k : Nat) (w : Word) : Clause := fun l => l.1 < n ∧ l.2 = !(point k w l.1)

def next (n k i : Nat) := if i+1 = k then 0 else if i+1 = n then k else i+1

def formula (n k : Nat) : CNF :=
  corners.map (block n k) ++ (List.range n).map fun i => Cycle.edge i (next n k i)

private def turn (n k i : Nat) : Assignment := fun j =>
  if i+1 = k ∨ i+1 = n then decide (j = i) else decide (j ≤ i)

variable {n k : Nat} (lo : 2 ≤ k) (hi : k+2 ≤ n)

private theorem corner (w : Word) : w ∈ corners := by
  obtain ⟨b,c⟩ := w
  cases b <;> cases c <;> decide

private theorem active {i} (h : i < n) : Uses (formula n k) i :=
  ⟨block n k (false,false),List.mem_append_left _ (List.mem_map_of_mem (corner _)),!(point k (false,false) i),h,rfl⟩

private theorem block_sat {w : Word} {v : Assignment} {i} (a : i < n)
    (ne : v i ≠ point k w i) : Sat v (block n k w) := by
  refine ⟨(i,v i),⟨a,?_⟩,rfl⟩
  change v i = !(point k w i)
  cases x : v i <;> cases y : point k w i <;> simp_all

include lo hi

private theorem same (w : Word) (i : Nat) : point k w (next n k i) = point k w i := by
  simp only [point,next]; grind

private theorem edge_sat (w : Word) {i} :
    Sat (point k w) (Cycle.edge i (next n k i)) := by
  have eq := same lo hi w i
  cases h : point k w i
  · exact ⟨(i,false),by simp [Cycle.edge,clause],h⟩
  exact ⟨(next n k i,true),by simp [Cycle.edge,clause],eq.trans h⟩

omit lo hi in
private theorem turn_sat {i j} (a : i < n) (ne : i ≠ j) :
    Sat (turn n k i) (Cycle.edge j (next n k j)) := by
  cases h : turn n k i j
  · exact ⟨(j,false),by simp [Cycle.edge,clause],h⟩
  refine ⟨(next n k j,true),by simp [Cycle.edge,clause],?_⟩
  change turn n k i (next n k j) = true
  simp [turn,next] at h ⊢
  grind

private theorem turn_block {i} (a : i < n) (w : Word) : Sat (turn n k i) (block n k w) := by
  have b : next n k i < n := by unfold next; grind
  by_cases ne : turn n k i i ≠ point k w i
  · exact block_sat a ne
  apply block_sat b
  have eq := same lo hi w i
  rw [eq,← Classical.not_not.mp ne]
  simp [turn,next]
  grind

private theorem point_ne {v w : Word} (ne : v ≠ w) :
    Sat (point k v) (block n k w) := by
  by_cases t : v.1 = w.1
  · apply block_sat (i := k) (by omega)
    simp [point]; exact fun e => ne (Prod.ext t e)
  apply block_sat (i := 0) (by omega)
  simpa [point,show 0 < k by omega]

theorem unsat : Unsat (formula n k) := by
  intro v m
  have up (i) (b : i < n) (p : v i = true) : v (next n k i) = true := by
    obtain ⟨l,r,u⟩ := m _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i,List.mem_range.mpr b,rfl⟩) :
      Cycle.edge i (next n k i) ∈ formula n k)
    simp [Cycle.edge,clause] at r
    rcases r with rfl | rfl
    · simp [p] at u
    exact u
  have chain {i j : Nat} (a : i ≤ j) (b : j < n) (s : j < k ∨ k ≤ i) (p : v i = true) :
      v j = true := by
    induction a with
    | refl => exact p
    | @step j h ih =>
      have t := up j (by omega) (ih (by omega) (by omega))
      simp only [next] at t
      grind
  let w := (v 0,v k)
  have constant (i) (a : i < n) : v i = point k w i := by
    apply Bool.eq_iff_iff.mpr
    by_cases b : i < k
    · simp only [point,w,b,↓reduceIte]
      refine ⟨fun p => ?_,chain (by omega) a (by omega)⟩
      have t := up (k-1) (by omega) (chain (by omega) (by omega) (by omega) p)
      simpa [next,show k-1+1 = k by omega] using t
    simp only [point,w,b,↓reduceIte]
    refine ⟨fun p => ?_,chain (by omega) a (by omega)⟩
    have t := up (n-1) (by omega) (chain (by omega) (by omega) (by omega) p)
    simpa [next,show n-1+1 = n by omega,show n ≠ k by omega] using t
  obtain ⟨l,⟨a,p⟩,q⟩ := m (block n k w) (List.mem_append_left _ (List.mem_map_of_mem (corner _)))
  rw [constant l.1 a,p] at q
  simp at q

theorem eligible : Eligible n (n+4) (formula n k) := by
  let W := corners.map (point k) ++ (List.range n).map (turn n k)
  have bound : Bounded (formula n k) n := by
    rintro i ⟨C,c,b,p⟩
    rcases List.mem_append.mp c with j | j
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp j
      exact p.1
    obtain ⟨r,t,rfl⟩ := List.mem_map.mp j
    have := List.mem_range.mp t
    simp [Cycle.edge,clause,next] at p
    grind
  apply Eligible.of_packing (W := W) bound (fun _ a => active a)
    (by simp [formula,corners]) (unsat lo hi) _ (by simp [W,corners])
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
  · apply List.Pairwise.imp_of_mem _ (by decide : corners.Nodup)
    intro v w _ _ ne C c
    rcases List.mem_append.mp c with r | r
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp r
      by_cases h : x = w
      · subst x; exact Or.inl (point_ne lo hi ne)
      exact Or.inr (point_ne lo hi (Ne.symm h))
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp r
    exact Or.inl (edge_sat lo hi _)
  · apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j x y ne C c
    rcases List.mem_append.mp c with r | r
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp r
      exact Or.inl (turn_block lo hi (List.mem_range.mp x) _)
    obtain ⟨s,m,rfl⟩ := List.mem_map.mp r
    by_cases h : i = s
    · subst s; exact Or.inr (turn_sat (List.mem_range.mp y) (Ne.symm ne))
    exact Or.inl (turn_sat (List.mem_range.mp x) h)
  · intro v u w p C c
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp u
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp p
    rcases List.mem_append.mp c with r | r
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp r
      exact Or.inr (turn_block lo hi (List.mem_range.mp m) _)
    obtain ⟨s,t,rfl⟩ := List.mem_map.mp r
    exact Or.inl (edge_sat lo hi _)

private theorem common (w : Word) {L : List Nat} (nd : L.Nodup) (lt : ∀ i ∈ L, i < n) :
    Common (formula n k) (point k w) L := by
  refine ⟨nd,fun i m => active (lt _ m),?_⟩
  intro C c no i m
  rcases List.mem_append.mp c with t | t
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp t
    have eq : w = v := Classical.byContradiction fun ne => no (point_ne lo hi ne)
    subst v
    exact ⟨lt _ m,rfl⟩
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp t
  exact False.elim (no (edge_sat lo hi w))

private theorem full (w : Word) : Common (formula n k) (point k w) (List.range n) :=
  common lo hi w List.nodup_range (fun _ m => List.mem_range.mp m)

private theorem side (w : Word) (earlier : List Word) (ne : w ∉ earlier) :
    Cost (formula n k) (point k w) (earlier.map (point k)) (min k (n-k)-1) := by
  refine Or.inr ⟨⟨_,full lo hi w,by rw [List.length_range]; omega⟩,?_⟩
  intro u m
  obtain ⟨v,r,rfl⟩ := List.mem_map.mp m
  by_cases a : w.1 = v.1
  · have b : w.2 ≠ v.2 := fun e => ne ((Prod.ext a e).symm ▸ r)
    refine ⟨List.range' k (n-k),common lo hi w (List.nodup_range' _) ?_,
      by rw [List.length_range']; omega,?_⟩
    · intro i p
      obtain ⟨j,t,e⟩ := List.mem_range'.mp p
      simp at e; omega
    · intro i p
      obtain ⟨j,t,e⟩ := List.mem_range'.mp p
      simp at e
      simp [point,show ¬i < k by omega,b]
  refine ⟨List.range k,common lo hi w List.nodup_range
    (fun i p => by have := List.mem_range.mp p; omega),by rw [List.length_range]; omega,?_⟩
  intro i p
  simp [point,List.mem_range.mp p,a]

theorem required {r} (refute : Refutes (formula n k) r) : 2*n + 2*min k (n-k) - 3 ≤ r := by
  let a : Word := (false,false)
  let b : Word := (true,true)
  let c : Word := (false,true)
  let d : Word := (true,false)
  have first : Cost (formula n k) (point k a) [] n :=
    Or.inr ⟨⟨_,full lo hi a,by simp⟩,by simp⟩
  have second : Cost (formula n k) (point k b) [point k a] (n-1) := by
    refine Or.inr ⟨⟨_,full lo hi b,by simp⟩,?_⟩
    intro w m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨_,full lo hi b,by rw [List.length_range]; omega,by simp [point,a,b]⟩
  have third := side lo hi c [b,a] (by decide)
  have fourth := side lo hi d [c,b,a] (by decide)
  have h := ((((Count.nil.cons first).cons second).cons third).cons fourth).lower
    refute
  omega

theorem lower : 2*n + 2*min k (n-k) - 3 ≤ B n (n+4) :=
  required lo hi ((B_spec n (n+4)).1 _ (eligible lo hi))

end Beavers.TwinCycle

namespace Beavers

theorem B_twin_cycle {n : Nat} (h : 4 ≤ n) : 2*n + 2*(n/2) - 3 ≤ B n (n+4) := by
  have t := TwinCycle.lower (n := n) (k := n/2) (by omega) (by omega)
  omega

end Beavers
