import Beavers.BlockWeight
import Beavers.Prefix

/-! Finite obstructions for shared lines. The tests are original
coordinates and possible OR outputs. We allow all unused coordinates
to be set to the same constant, which can satisfy a spare gate clause. -/
namespace Beavers.Certificate.Blocks
open Reuse

abbrev Tests := List (Lit × Lit)

def signs (n : Nat) := (List.range n).flatMap fun i => [(i,false),(i,true)]

theorem in_signs {l : Lit} {n} (h : l.1 < n) : l ∈ signs n := by
  obtain ⟨i,b⟩ := l
  exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr h,by cases b <;> simp⟩

def axes (n : Nat) : Tests := (signs n).map fun l => (l,l)
def tests (n : Nat) : Tests :=
  (signs n).flatMap fun x => (signs n).map fun y => (x,y)

def test (p : Lit × Lit) (k : Nat) := litVal k.testBit p.1 || litVal k.testBit p.2
def pad (n : Nat) (b : Bool) (k i : Nat) := if i < n then k.testBit i else b
def assign (n : Nat) (b : Bool) (x y : Lit) (z k : Nat) :=
  setVar (pad n b k) z (litVal (pad n b k) x || litVal (pad n b k) y)

/-- One coordinate is either constant, a signed projection, or the chosen OR. -/
def Represents (v : Nat → Assignment) (T : Tests) :=
  ∀ i, (∃ b, ∀ k, v k i = b) ∨ ∃ p ∈ T, ∀ k, v k i = test p k

variable {n : Nat} {blocks : Reuse.Blocks} {v : Nat → Assignment} {T : Tests}

def Includes (n : Nat) (x y : Lit) (T : Tests) :=
  axes n ⊆ T ∧ (x.1 < n → y.1 < n → (x,y) ∈ T)

theorem represents {x y} (z b) (h : Includes n x y T) :
    Represents (assign n b x y z) T := by
  intro i
  have proj (l : Lit) (lt : l.1 < n)
      (e : ∀ k, assign n b x y z k i = litVal k.testBit l) :
      ∃ p ∈ T, ∀ k, assign n b x y z k i = test p k :=
    ⟨_,h.1 (List.mem_map_of_mem (in_signs lt)),fun k => by simpa [test] using e k⟩
  by_cases hit : i = z
  · by_cases a : x.1 < n
    · by_cases c : y.1 < n
      · exact .inr ⟨_,h.2 a c,by simp [assign,setVar,hit,pad,test,litVal,a,c]⟩
      by_cases g : b = y.2
      · exact .inl ⟨true,by simp [assign,setVar,hit,pad,litVal,c,g]⟩
      exact .inr (proj x a (by simp [assign,setVar,hit,litVal,pad,a,c,g]))
    by_cases c : y.1 < n
    · by_cases g : b = x.2
      · exact .inl ⟨true,by simp [assign,setVar,hit,pad,litVal,a,g]⟩
      exact .inr (proj y c (by simp [assign,setVar,hit,pad,litVal,a,c,g]))
    exact .inl ⟨(b == x.2 || b == y.2),by simp [assign,setVar,hit,pad,litVal,a,c]⟩
  by_cases a : i < n
  · exact .inr (proj (i,true) a (by simp [assign,setVar,hit,pad,litVal,a]))
  exact .inl ⟨b,by simp [assign,setVar,hit,pad,a]⟩

theorem includes_all (n x y) : Includes n x y (tests n) := by
  have pairs {i j} (u : i ∈ signs n) (v : j ∈ signs n) : (i,j) ∈ tests n :=
    List.mem_flatMap.mpr ⟨_,u,List.mem_map_of_mem v⟩
  refine ⟨?_,fun a b => pairs (in_signs a) (in_signs b)⟩
  intro l m
  obtain ⟨x,u,rfl⟩ := List.mem_map.mp m
  exact pairs u u

instance (Q p) : Decidable (Crosses Q (test p)) := by
  unfold Crosses; infer_instance

def Good (T : Tests) (P Q : Reuse.Blocks) :=
  Q ⊆ P ∧ 2 ≤ Q.length ∧ Q.Nodup ∧ ∀ p ∈ T, Crosses Q (test p)

instance (T P Q) : Decidable (Good T P Q) := by unfold Good; infer_instance

theorem family {Q} (rep : Represents v T) (good : Good T blocks Q) :
    Family v blocks Q := by
  obtain ⟨sub,len,nd,ok⟩ := good
  refine ⟨sub,len,nd,fun i => ?_⟩
  rcases rep i with ⟨b,h⟩ | ⟨p,m,e⟩
  · exact .inr ⟨b,fun _ _ k _ => h k⟩
  simpa only [e] using ok p m

def Links (T : Tests) (A B D : Block) :=
  ∃ k ∈ D, ∀ p ∈ T, ∃ l ∈ A ++ B, test p l = test p k

instance (T A B D) : Decidable (Links T A B D) := by unfold Links; infer_instance

theorem between {A B D} (rep : Represents v T) (pos : 0 < A.length)
    (h : Links T A B D) : Between v A B D := by
  obtain ⟨k,m,r⟩ := h
  refine ⟨k,m,fun i => ?_⟩
  rcases rep i with ⟨b,h⟩ | ⟨p,u,e⟩
  · obtain ⟨a,t⟩ := List.exists_mem_of_length_pos pos
    exact ⟨a,List.mem_append.mpr (.inl t),(h a).trans (h k).symm⟩
  obtain ⟨l,a,t⟩ := r p u
  exact ⟨l,a,(e l).trans (t.trans (e k).symm)⟩

def missed (n c : Nat) (B : Block) :=
  B.any fun k => (List.range n).all fun i => !(c.testBit (index (i,k.testBit i)))

theorem one {m} {inputs : List Nat} (e : Eligible n m (inputs.map (decode n)))
    (nd : blocks.Nodup) (check : ∀ c ∈ inputs, (blocks.filter (missed n c)).length ≤ 1)
    (b : Bool) (x y : Lit) (z : Nat) (fresh : ¬ Uses (inputs.map (decode n)) z) :
    ∀ C ∈ inputs.map (decode n), count blocks (Touch (assign n b x y z) anyPoint C) ≤ 1 := by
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
    n ⟨(i,k.testBit i),⟨lt,hit⟩,by simp [assign,setVar,ne,pad,lt]⟩
  simp [no]

def Points (n : Nat) (inputs : List Nat) (P : Reuse.Blocks) :=
  P.Nodup ∧ P.length = inputs.length ∧ (∀ X ∈ P, 0 < X.length) ∧
  ∀ c ∈ inputs, (P.filter (missed n c)).length ≤ 1

instance (n inputs P) : Decidable (Points n inputs P) := by unfold Points; infer_instance

def Check (n : Nat) (inputs : List Nat) (P Q : Reuse.Blocks) (a b : Block) : Prop :=
  Points n inputs P ∧ Good (tests n) P Q ∧ Good (tests n) P [a,b] ∧
  ∀ X ∈ Q, Links (tests n) X a b ∧ Links (tests n) X b a

instance (n inputs P Q a b) : Decidable (Check n inputs P Q a b) := by
  unfold Check; infer_instance

theorem obstruction {inputs P Q a b m} (e : Eligible n m (inputs.map (decode n)))
    (ok : Check n inputs P Q a b) :
    Obstruction (inputs.map (decode n)) (inputs.map (decode n)).length := by
  obtain ⟨⟨nd,len,pos,check⟩,left,right,links⟩ := ok
  rw [List.length_map,← len]
  intro x y z fresh u v R
  have r := represents z false (includes_all n x y)
  have s := family r left
  apply families s (family r right) _ _ (one e nd check false x y z fresh) _ R
  · intro X h
    have j := pos _ (s.sub h)
    exact ⟨between r j (links X h).1,between r j (links X h).2⟩
  · intro X h
    exact List.exists_mem_of_length_pos (pos X h)
  · exact fun C c B _ k _ => sat_gates (pad n false k) u v C c

theorem lower {inputs P Q a b m} (e : Eligible n m (inputs.map (decode n)))
    (no : ¬ Prefix.Cheap (inputs.map (decode n)) (m+5))
    (ok : Check n inputs P Q a b) : m+5 ≤ B n m := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨G,r,f,d,h,l⟩ := (B_spec n m).1 _ e
  obtain ⟨J,t,p,j,k⟩ := Reuse.ordinary e.toHard (obstruction e ok) d h (by rw [e.size]; omega)
  exact no ⟨J,t,p,j,by omega⟩

end Beavers.Certificate.Blocks
