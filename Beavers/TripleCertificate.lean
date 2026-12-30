import Beavers.BlockCertificate
import Beavers.ThreeBlocks

/-! A finite certificate ruling out two merges for every introduction.
Two different choices of a third family may be used, each valid for
all gates except one unordered pair of arguments. -/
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
    (ok : Triple T P X Y Z) {x y z} (fresh : ¬ Uses (inputs.map (decode n)) z)
    (u : z ≠ x) (v : z ≠ y) (inc : Includes n x y T)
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

def except (n : Nat) (p : Nat × Nat) := (tests n).filter (· != p)

private theorem includes_except {x y n} {p : Nat × Nat} (ne : p.1 ≠ p.2)
    (diff : (min x y,max x y) ≠ p) : Includes n x y (except n p) := by
  constructor
  · intro i h
    have d : (i,i) ≠ p := by rintro rfl; contradiction
    exact List.mem_filter.mpr ⟨(includes_all n x y).1 _ h,by simp [d]⟩
  · intro a b
    exact List.mem_filter.mpr ⟨(includes_all n x y).2 a b,by simp [diff]⟩

theorem two_obstruction {Z' p q} (e : Eligible n m (inputs.map (decode n)))
    (pts : Points n inputs P) (k : p.1 ≠ p.2) (l : q.1 ≠ q.2) (diff : p ≠ q)
    (a : Triple (except n p) P X Y Z) (b : Triple (except n q) P X Y Z') :
    TwoObstruction (inputs.map (decode n)) := by
  intro x y z f u v U s
  by_cases hit : (min x y,max x y) = p
  · exact certified e pts b f u v (includes_except l (hit ▸ diff)) s
  exact certified e pts a f u v (includes_except k hit) s

theorem lower_of_two {F} (e : Eligible n m F) (no : ¬ Prefix.Cheap F (m+6))
    (h : TwoObstruction F) : m+6 ≤ B n m := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨G,r,f,d,a,l⟩ := (B_spec n m).1 _ e
  obtain ⟨J,t,p,j,k⟩ := ordinary_of_two e.toHard h d a (by rw [e.size]; omega)
  exact no ⟨J,t,p,j,by omega⟩

end Beavers.Certificate.Blocks
