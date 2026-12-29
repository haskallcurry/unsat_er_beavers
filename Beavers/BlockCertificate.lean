import Beavers.BlockWeight
import Beavers.Prefix

/-! A finite obstruction for the one possible shared line of a
short proof with a gate. Test every original coordinate and possible
gate output. Index n is constant false and represents any unused
variable. -/
namespace Beavers.Certificate.Blocks
open Reuse

private def test (i j k : Nat) := k.testBit i || k.testBit j
private def assign (x y z k : Nat) := setVar k.testBit z (test x y k)

variable {n : Nat} {blocks : Reuse.Blocks}
variable (limit : ∀ B ∈ blocks, ∀ k ∈ B, k < 2^n)

include limit in
private theorem coordinates (x y z i) :
    ∃ j ∈ List.range (n+1), ∃ l ∈ List.range (n+1), ∀ B ∈ blocks, ∀ k ∈ B,
      assign x y z k i = test j l k := by
  have eq (k : Nat) (u : k < 2^n) (t : Nat) : k.testBit t = k.testBit (min t n) := by
    by_cases h : t ≤ n
    · rw [Nat.min_eq_left h]
    have low : n ≤ t := by omega
    rw [Nat.min_eq_right low,Nat.testBit_lt_two_pow u,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u (Nat.pow_le_pow_right (by decide) low))]
  have m (t) : min t n ∈ List.range (n+1) := List.mem_range.mpr (by omega)
  by_cases u : i = z
  · refine ⟨_,m x,_,m y,fun B r k s => ?_⟩
    simp only [assign,setVar,u,↓reduceIte,test]
    rw [eq k (limit _ r k s) x,eq k (limit _ r k s) y]
  refine ⟨_,m i,_,m i,fun B r k s => ?_⟩
  simp [assign,setVar,u,test,eq k (limit _ r k s) i]

private instance (Q i j) : Decidable (Crosses Q (test i j)) := by
  unfold Crosses; infer_instance

include limit in
private theorem family {Q} (x y z) (sub : Q ⊆ blocks) (len : 2 ≤ Q.length)
    (nd : Q.Nodup) (ok : ∀ i ∈ List.range (n+1), ∀ j ∈ List.range (n+1), Crosses Q (test i j)) :
    Family (assign x y z) blocks Q := by
  refine ⟨sub,len,nd,fun i => ?_⟩
  obtain ⟨j,m,k,l,e⟩ := coordinates limit x y z i
  rcases ok j m k l with ⟨B,r,⟨c,u,f⟩,d,v,g⟩ | ⟨w,h⟩
  · exact Or.inl ⟨B,r,⟨c,u,(e B (sub r) _ u).trans f⟩,d,v,(e B (sub r) _ v).trans g⟩
  · exact Or.inr ⟨w,fun B r c u => (e B (sub r) c u).trans (h B r c u)⟩

private def Links (n : Nat) (A B T : Block) :=
  ∃ k ∈ T, ∀ i ∈ List.range (n+1), ∀ j ∈ List.range (n+1), ∃ v ∈ A ++ B,
    test i j v = test i j k

private instance (n A B T) : Decidable (Links n A B T) := by unfold Links; infer_instance

include limit in
private theorem between {A B T} (x y z) (s : A ∈ blocks) (t : B ∈ blocks)
    (u : T ∈ blocks) (h : Links n A B T) : Between (assign x y z) A B T := by
  obtain ⟨k,m,r⟩ := h
  refine ⟨k,m,fun i => ?_⟩
  obtain ⟨j,n,l,w,e⟩ := coordinates limit x y z i
  obtain ⟨v,q,f⟩ := r j n l w
  refine ⟨v,q,?_⟩
  rcases List.mem_append.mp q with d | d
  · exact (e A s v d).trans (f.trans (e T u k m).symm)
  · exact (e B t v d).trans (f.trans (e T u k m).symm)

private def missed (n c : Nat) (B : Block) :=
  B.any fun k => (List.range n).all fun i => !(c.testBit (index (i,k.testBit i)))

private theorem one {m} {inputs : List Nat} (e : Eligible n m (inputs.map (decode n)))
    (nd : blocks.Nodup) (check : ∀ c ∈ inputs, (blocks.filter (missed n c)).length ≤ 1)
    (x y z : Nat) (fresh : ¬ Uses (inputs.map (decode n)) z) :
    ∀ C ∈ inputs.map (decode n), count blocks (Touch (assign x y z) anyPoint C) ≤ 1 := by
  classical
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
  have ne : i ≠ z := fun eq => fresh (eq ▸ e.active i lt)
  have no : c.testBit (index (i,k.testBit i)) = false := Bool.eq_false_iff.mpr fun hit =>
    n ⟨(i,k.testBit i),⟨lt,hit⟩,by simp [assign,setVar,ne]⟩
  simp [no]

def Check (n : Nat) (inputs : List Nat) (P Q : Reuse.Blocks) (a b : Block) : Prop :=
  P.Nodup ∧ P.length = inputs.length ∧ (∀ X ∈ P, 0 < X.length) ∧
  (∀ X ∈ P, ∀ k ∈ X, k < 2^n) ∧
  (∀ c ∈ inputs, (P.filter (missed n c)).length ≤ 1) ∧
  Q ⊆ P ∧ 2 ≤ Q.length ∧ Q.Nodup ∧
  [a,b] ⊆ P ∧ [a,b].Nodup ∧
  (∀ i ∈ List.range (n+1), ∀ j ∈ List.range (n+1),
    Crosses Q (test i j) ∧ Crosses [a,b] (test i j)) ∧
  ∀ X ∈ Q, Links n X a b ∧ Links n X b a

set_option synthInstance.maxSize 512 in
instance (n inputs P Q a b) : Decidable (Check n inputs P Q a b) := by
  unfold Check; infer_instance

theorem obstruction {inputs P Q a b m} (e : Eligible n m (inputs.map (decode n)))
    (ok : Check n inputs P Q a b) :
    Obstruction (inputs.map (decode n)) (inputs.map (decode n)).length := by
  obtain ⟨nd,len,pos,small,check,sub,two,uniq,sub',uniq',cross,links⟩ := ok
  rw [List.length_map,← len]
  intro x y z fresh u v R
  have s := family small x y z sub two uniq (fun i r j t => (cross i r j t).1)
  have t := family small x y z sub' (by simp) uniq' (fun i r j t => (cross i r j t).2)
  have ca := sub' (List.mem_cons_self (a := a))
  have cb := sub' (List.mem_cons_of_mem _ (List.mem_cons_self (a := b)))
  apply families s t _ _ (one e nd check x y z fresh) _ R
  · intro X h
    exact ⟨between small x y z (s.sub h) ca cb (links X h).1,
      between small x y z (s.sub h) cb ca (links X h).2⟩
  · intro X h
    exact List.exists_mem_of_length_pos (pos X h)
  · exact fun C c B _ k _ => sat_gates k.testBit u v C c

theorem lower {inputs P Q a b m} (e : Eligible n m (inputs.map (decode n)))
    (no : ¬ Prefix.Cheap (inputs.map (decode n)) (m+5))
    (ok : Check n inputs P Q a b) : m+5 ≤ B n m := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨G,r,f,d,h,l⟩ := (B_spec n m).1 _ e
  obtain ⟨J,t,p,j,k⟩ := Reuse.ordinary e.toHard (obstruction e ok) d h (by rw [e.size]; omega)
  exact no ⟨J,t,p,j,by omega⟩

end Beavers.Certificate.Blocks
