import Beavers.BlockCertificate
import Beavers.ThreeBlocks

/-! A finite certificate ruling out two merges for every introduction.
For each signed pair, one of two triples of families must work. -/
namespace Beavers.Certificate.Blocks
open Reuse

def Joined (T : Tests) (X Y : Reuse.Blocks) :=
  ∀ A ∈ X, ∀ B ∈ Y, ∀ D ∈ Y, Links T A B D

instance (T X Y) : Decidable (Joined T X Y) := by unfold Joined; infer_instance

def Triple (T : Tests) (P X Y Z : Reuse.Blocks) :=
  Good T P X ∧ Good T P Y ∧ Good T P Z ∧ Joined T X Y ∧ Joined T X Z ∧ Joined T Y Z

instance (T P X Y Z) : Decidable (Triple T P X Y Z) := by unfold Triple; infer_instance

variable {n m : Nat} {T : Tests} {inputs : List Nat} {P X Y Z : Reuse.Blocks}

private theorem certified (e : Eligible n m (inputs.map (decode n))) (pts : Points n inputs P)
    (ok : Triple T P X Y Z) {x y : Lit} {z} (fresh : ¬ Uses (inputs.map (decode n)) z)
    (u : z ≠ x.1) (v : z ≠ y.1) (inc : Includes n x y T)
    {U} (spare : Spare (inputs.map (decode n)) z U) :
    ThreeWeights (inputs.map (decode n)) (gates x y z ++ U) := by
  obtain ⟨b,h⟩ := spare
  obtain ⟨nd,len,pos,check⟩ := pts
  obtain ⟨a,c,d,xy,xz,yz⟩ := ok
  have r := represents z b inc
  have link {A B} (s : Good T P A) (t : Joined T A B) : Linked (assign n b x y z) A B :=
    fun C m D p E q => between r (pos C (s.1 m)) (t C m D p E q)
  apply three_families (family r a) (family r c) (family r d) (link a xy) (link a xz)
    (link c yz) (fun A p => List.exists_mem_of_length_pos (pos _ p))
    (by simpa using len) (one e nd check b x y z fresh)
  intro C t _ _ k _
  rcases List.mem_append.mp t with i | i
  · exact sat_gates (pad n b k) u v C i
  obtain ⟨j,f,ne,l⟩ := h C i
  have out : ¬ j < n := fun lt => f (e.active j lt)
  exact ⟨(j,b),l,by simp [assign,setVar,ne,pad,out]⟩

/-- Test one signed gate at a time. Unused inputs reduce to signed
projections or constants, already covered by any of these tests. -/
theorem two_obstruction {X' Y' Z'} (e : Eligible n m (inputs.map (decode n)))
    (pts : Points n inputs P) (pos : 0 < n)
    (ok : ∀ x ∈ signs n, ∀ y ∈ signs n,
      Triple ((x,y) :: axes n) P X Y Z ∨ Triple ((x,y) :: axes n) P X' Y' Z') :
    TwoObstruction (inputs.map (decode n)) := by
  intro x y z f u v U s
  let clip (l : Lit) : Lit := if l.1 < n then l else (0,true)
  have fine (l) : clip l ∈ signs n := in_signs (by unfold clip; split; assumption; exact pos)
  have inc : Includes n x y ((clip x,clip y) :: axes n) :=
    ⟨List.subset_cons_of_subset _ (List.Subset.refl _),fun a b => by simp [clip,a,b]⟩
  rcases ok _ (fine x) _ (fine y) with t | t
  · exact certified e pts t f u v inc s
  exact certified e pts t f u v inc s

theorem cost_of_two {F k} (e : Eligible n m F) (no : ¬ Prefix.Cheap F (m+6))
    (h : TwoObstruction F) (p : Refutes F k) : m+6 ≤ k := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨G,r,f,d,a,l⟩ := p
  obtain ⟨J,t,p,j,b⟩ := ordinary_of_two e.toHard h d a (by rw [e.size]; omega)
  exact no ⟨J,t,p,j,by omega⟩

end Beavers.Certificate.Blocks
