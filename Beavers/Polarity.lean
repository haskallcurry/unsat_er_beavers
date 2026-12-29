import Beavers.Distance

namespace Beavers

/-- All clauses falsified by the constant assignment !b still contain
every literal of polarity b indexed by L. -/
def Retains (F : CNF) (b : Bool) (L : List Nat) :=
  ∀ C ∈ F, ¬ Sat (fun _ => !b) C → ∀ i ∈ L, C (i,b)

private theorem Retains.common {F b n} (h : Retains F b (List.range n)) (u : Unsat F) :
    Distance.Common F (fun _ => !b) (List.range n) := by
  refine ⟨List.nodup_range,?_,?_⟩
  · intro i m
    apply Classical.byContradiction
    intro no
    apply u (fun _ => !b)
    intro C c
    exact Classical.byContradiction fun t => no ⟨C,c,b,h C c t i m⟩
  · intro C c t i m
    simpa using h C c t i m

/-- Charge at least p resolutions to the all-false assignment,
and at least q-1 further resolutions to the all-true assignment. -/
theorem polarity_lower {F p q k} (hp : Retains F true (List.range p))
    (hq : Retains F false (List.range q)) (proof : Refutes F k) : p+q-1 ≤ k := by
  have u := sound proof
  have a : Distance.Cost F (fun _ => false) [] p :=
    Or.inr ⟨⟨_,hp.common u,by simp⟩,by simp⟩
  have b : Distance.Cost F (fun _ => true) [fun _ => false] (q-1) := by
    by_cases zero : q = 0
    · exact Or.inl (by omega)
    refine Or.inr ⟨⟨_,hq.common u,by simp⟩,?_⟩
    intro w m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨_,hq.common u,by rw [List.length_range]; omega,by simp⟩
  have t := ((Distance.Count.nil.cons a).cons b).lower proof
  omega

end Beavers
