import Beavers.BlockWeight
import Beavers.FiveTenOrdinary

/-! Ten private blocks for the five-variable example. Blocks 3 and 7
form one family, blocks 5 and 9 another, numbering from zero.
Check both original coordinates and possible gate outputs. Index 5 is
constant false and also represents any unused variable. -/
namespace Beavers.Certificate.FiveTen
open Reuse

private def p : Block := [6,7,23]
private def q : Block := [16,18,20]
private def a : Block := [10,14,26]
private def b : Block := [28,29,31]

private def blocks : Blocks :=
  [[0,2,3], [4,12], [5,17,21], p, [8,24,25], a, [11,13,15], q, [19,27], b]

private def test (i j k : Nat) := k.testBit i || k.testBit j
private def assign (x y z k : Nat) := setVar k.testBit z (test x y k)

private theorem coordinates (x y z i) :
    ∃ j ∈ List.range 6, ∃ l ∈ List.range 6, ∀ B ∈ blocks, ∀ k ∈ B,
      assign x y z k i = test j l k := by
  have limit : ∀ B ∈ blocks, ∀ k ∈ B, k < 2^5 := by decide
  have eq (k : Nat) (u : k < 2^5) (t : Nat) : k.testBit t = k.testBit (min t 5) := by
    by_cases h : t ≤ 5
    · rw [Nat.min_eq_left h]
    have low : 5 ≤ t := by omega
    rw [Nat.min_eq_right low,Nat.testBit_lt_two_pow u,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u (Nat.pow_le_pow_right (by decide) low))]
  have m (t) : min t 5 ∈ List.range 6 := List.mem_range.mpr (by omega)
  by_cases u : i = z
  · refine ⟨_,m x,_,m y,fun B r k s => ?_⟩
    simp only [assign,setVar,u,↓reduceIte,test]
    rw [eq k (limit _ r k s) x,eq k (limit _ r k s) y]
  refine ⟨_,m i,_,m i,fun B r k s => ?_⟩
  simp [assign,setVar,u,test,eq k (limit _ r k s) i]

private instance (Q i j) : Decidable (Crosses Q (test i j)) := by
  unfold Crosses; infer_instance

private theorem family {Q} (x y z) (sub : Q ⊆ blocks) (len : 2 ≤ Q.length)
    (nd : Q.Nodup) (ok : ∀ i ∈ List.range 6, ∀ j ∈ List.range 6, Crosses Q (test i j)) :
    Family (assign x y z) blocks Q := by
  refine ⟨sub,len,nd,fun i => ?_⟩
  obtain ⟨j,m,k,l,e⟩ := coordinates x y z i
  rcases ok j m k l with ⟨B,r,⟨c,u,f⟩,d,v,g⟩ | ⟨w,h⟩
  · exact Or.inl ⟨B,r,⟨c,u,(e B (sub r) _ u).trans f⟩,d,v,(e B (sub r) _ v).trans g⟩
  · exact Or.inr ⟨w,fun B r c u => (e B (sub r) c u).trans (h B r c u)⟩

private def Links (A B T : Block) :=
  ∃ k ∈ T, ∀ i ∈ List.range 6, ∀ j ∈ List.range 6, ∃ v ∈ A ++ B,
    test i j v = test i j k

private instance (A B T) : Decidable (Links A B T) := by unfold Links; infer_instance

private theorem between {A B T} (x y z) (s : A ∈ blocks) (t : B ∈ blocks)
    (u : T ∈ blocks) (h : Links A B T) : Between (assign x y z) A B T := by
  obtain ⟨k,m,r⟩ := h
  refine ⟨k,m,fun i => ?_⟩
  obtain ⟨j,n,l,w,e⟩ := coordinates x y z i
  obtain ⟨v,q,f⟩ := r j n l w
  refine ⟨v,q,?_⟩
  rcases List.mem_append.mp q with d | d
  · exact (e A s v d).trans (f.trans (e T u k m).symm)
  · exact (e B t v d).trans (f.trans (e T u k m).symm)

private def missed (c : Nat) (B : Block) :=
  B.any fun k => (List.range 5).all fun i => !(c.testBit (index (i,k.testBit i)))

private theorem one (x y z : Nat) (fresh : ¬ Uses formula z) :
    ∀ C ∈ formula, count blocks (Touch (assign x y z) anyPoint C) ≤ 1 := by
  classical
  have check : ∀ c ∈ inputs, (blocks.filter (missed c)).length ≤ 1 := by decide +kernel
  have nd : blocks.Nodup := by decide
  intro C m
  obtain ⟨c,u,rfl⟩ := List.mem_map.mp m
  apply Nat.le_trans _ (check c u)
  unfold count
  apply (nd.sublist List.filter_sublist).length_le_of_subset
  intro B h
  obtain ⟨v,w⟩ := List.mem_filter.mp h
  obtain ⟨k,d,_,n⟩ := of_decide_eq_true w
  refine List.mem_filter.mpr ⟨v,List.any_eq_true.mpr ⟨k,d,List.all_eq_true.mpr ?_⟩⟩
  intro i l
  have lt := List.mem_range.mp l
  have ne : i ≠ z := fun e => fresh (e ▸ instance_ok.active i lt)
  have no : c.testBit (index (i,k.testBit i)) = false := Bool.eq_false_iff.mpr fun hit =>
    n ⟨(i,k.testBit i),⟨lt,hit⟩,by simp [assign,setVar,ne]⟩
  simp [no]

theorem obstruction : Obstruction formula 10 := by
  intro x y z fresh u v R
  have s : Family (assign x y z) blocks [p,q] :=
    family x y z (by decide) (by decide) (by decide) (by decide +kernel)
  have t : Family (assign x y z) blocks [a,b] :=
    family x y z (by decide) (by decide) (by decide) (by decide +kernel)
  have links : ∀ X ∈ [p,q], Links X a b ∧ Links X b a := by decide +kernel
  apply families s t _ _ (one x y z fresh) _ R
  · intro X m
    exact ⟨between x y z (s.sub m) (by decide) (by decide) (links X m).1,
      between x y z (s.sub m) (by decide) (by decide) (links X m).2⟩
  · intro B m
    exact List.exists_mem_of_length_pos ((show ∀ B ∈ blocks, 0 < B.length by decide) B m)
  · exact fun C c B _ k _ => sat_gates k.testBit u v C c

theorem lower : 15 ≤ B 5 10 := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨G,r,e,d,m,l⟩ := (B_spec 5 10).1 formula instance_ok
  obtain ⟨J,t,p,j,k⟩ := Reuse.ordinary instance_ok.toHard obstruction d m
    (by rw [instance_ok.size]; omega)
  exact ordinary ⟨J,t,p,j,by omega⟩

end Beavers.Certificate.FiveTen
