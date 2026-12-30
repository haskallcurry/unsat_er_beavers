import Beavers.Core

/-! The two inputs are literals. Negation costs no steps, whether
it is applied to an original input or an earlier gate output. -/
namespace Beavers

theorem models_gates_iff {v : Assignment} {x y : Lit} {z : Nat} :
    Models v (gates x y z) ↔ v z = (litVal v x || litVal v y) := by
  have neg (l : Lit) : v (negate l).1 = (negate l).2 ↔ v l.1 ≠ l.2 := by
    cases a : v l.1 <;> cases b : l.2 <;> simp [negate,a,b]
  simp only [Models,gates,List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,
    forall_eq,Sat,clause,or_and_right,exists_or,exists_eq_left,neg,litVal]
  cases h : v z <;> simp <;> grind

/-- Two negative inputs implement NAND. -/
theorem models_nand {v : Assignment} {x y z : Nat} :
    Models v (gates (x,false) (y,false) z) ↔ v z = !(v x && v y) := by
  rw [models_gates_iff]
  cases a : v x <;> cases b : v y <;> simp [litVal,a,b]

/-- A negative occurrence of the first output is legal in the next gate. -/
example : Derive [] (gates (2,false) (0,true) 3 ++ gates (0,false) (1,false) 2 ++ []) 0 2 := by
  rw [List.append_assoc]
  apply Derive.ext _ _ _ _ _ (by decide) (by decide)
  · exact Derive.start.ext _ _ _ (by simp [Uses]) (by decide) (by decide)
  simp [Uses,gates,clause,negate]

end Beavers
