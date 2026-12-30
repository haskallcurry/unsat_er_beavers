import Beavers.SimplexRectangle
import Beavers.Number

/-! Require the assignment to be a simplex codeword, then exclude
each codeword with one full clause. Adding one message bit introduces
one free coordinate and the XOR of that bit with every old coordinate.
These XOR constraints are input clauses. -/
namespace Beavers.Simplex
open Classical

def block (k a : Nat) : Clause := fun l => l.1 < width k ∧ l.2 = !(point k a l.1)

structure Test where
  level : Nat
  index : Nat
  old : Bool
  bit : Bool

def Test.check (t : Test) : Clause :=
  clause [(t.index,!t.old),(width t.level,!t.bit),(2^t.level + t.index,t.old ^^ t.bit)]

private def four (k i : Nat) : List Test :=
  [⟨k,i,false,false⟩,⟨k,i,false,true⟩,⟨k,i,true,false⟩,⟨k,i,true,true⟩]

def tests : Nat → List Test
  | 0 => []
  | k+1 => tests k ++ (List.range (width k)).flatMap (four k)

def formula (k : Nat) : CNF :=
  (List.range (2^k)).map (block k) ++ (tests k).map Test.check

def count (k : Nat) := 2^k + 4*(width k-k)

variable {a i j k : Nat} {b c : Bool} {v : Assignment} {t : Test}

private theorem in_four : t ∈ four k i ↔ t.level = k ∧ t.index = i := by
  obtain ⟨l,x,y,z⟩ := t
  cases y <;> cases z <;> simp [four]

theorem in_tests : t ∈ tests k ↔ t.level < k ∧ t.index < width t.level := by
  induction k with
  | zero => simp [tests]
  | succ k ih =>
    rw [tests,List.mem_append,ih,List.mem_flatMap]
    simp only [in_four,List.mem_range]
    constructor
    · rintro (h | ⟨i,m,e,rfl⟩)
      · omega
      exact ⟨by omega,by rwa [e]⟩
    intro h
    by_cases e : t.level = k
    · exact Or.inr ⟨_,by rw [← e]; exact h.2,e,rfl⟩
    left; omega

private theorem nd (k) : (tests k).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [tests,List.nodup_append]
    refine ⟨ih,List.pairwise_flatMap.mpr ⟨?_,?_⟩,?_⟩
    · intro i _
      have aux : ∀ x y, (four x y).Nodup := by simp [four]
      exact aux k i
    · apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i j _ _ ne t m u n eq
      subst u; exact ne ((in_four.mp m).2.symm.trans (in_four.mp n).2)
    intro x m y n eq
    subst y
    obtain ⟨i,_,e⟩ := List.mem_flatMap.mp n
    exact (Nat.ne_of_lt (in_tests.mp m).1) (in_four.mp e).1

theorem size (k : Nat) : (formula k).length = count k := by
  have len : (tests k).length = 4*(width k-k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have aux (n) : ((List.range n).flatMap (four k)).length = n*4 := by
        induction n with
        | zero => rfl
        | succ n g =>
          rw [List.range_succ,List.flatMap_append,List.length_append,g,Nat.succ_mul]
          rfl
      have := Nat.lt_two_pow_self (n := k)
      have := width_add k
      rw [tests,List.length_append,ih,aux,width_succ]; omega
  simp [formula,count,len]

theorem check_iff : Sat v (Test.check ⟨k,i,b,c⟩) ↔
    (v i = b → v (width k) = c → v (2^k+i) = (b ^^ c)) := by
  simp [Sat,Test.check,clause]
  cases b <;> cases c <;> cases v i <;> cases v (width k) <;> simp

theorem test_bound (h : t ∈ tests k) :
    ∀ l, t.check l → l.1 < width k := by
  obtain ⟨lt,m⟩ := in_tests.mp h
  have le : width (t.level+1) ≤ width k := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) lt
    unfold width; omega
  rw [width_succ] at le
  have := Nat.two_pow_pos t.level
  intro l p
  simp [Test.check,clause] at p
  rcases p with rfl | rfl | rfl <;> simp <;> omega

theorem point_checks (u : a < 2^k) (m : t ∈ tests k) : Sat (point k a) t.check := by
  induction k generalizing a with
  | zero => simp [tests] at m
  | succ k ih =>
    obtain ⟨x,b,h,rfl⟩ := decompose u
    obtain ⟨lt,tiny⟩ := in_tests.mp m
    by_cases low : t.level < k
    · have mem : t ∈ tests k := in_tests.mpr ⟨low,tiny⟩
      obtain ⟨l,p,q⟩ := ih h mem
      exact ⟨l,p,(left h (test_bound mem _ p) _).trans q⟩
    obtain ⟨j,i,o,d⟩ := t
    change j < k+1 at lt
    change ¬ j < k at low
    have e : j = k := by omega
    subst j
    rw [check_iff,left h tiny,center h,right h tiny]
    intro r s
    rw [r,s]

theorem block_iff : Sat v (block k a) ↔ ∃ i < width k, v i ≠ point k a i := by
  constructor
  · rintro ⟨l,⟨m,e⟩,h⟩
    exact ⟨_,m,by rw [h,e]; simp⟩
  rintro ⟨i,m,ne⟩
  exact ⟨(i,v i),⟨m,by simpa using (Bool.eq_not_of_ne ne)⟩,rfl⟩

theorem checks_force (ok : ∀ t ∈ tests k, Sat v t.check) :
    ∃ a < 2^k, ∀ i < width k, v i = point k a i := by
  induction k with
  | zero => exact ⟨0,by decide,by simp [width]⟩
  | succ k ih =>
    obtain ⟨x,h,q⟩ := ih (fun t m => ok _ (List.mem_append_left _ m))
    refine ⟨_,put_lt (v (width k)) h,?_⟩
    intro i p
    by_cases small : i < width k
    · rw [left h small,q _ small]
    by_cases eq : i = width k
    · subst i; rw [center h]
    rw [width_succ] at p
    have := width_add k
    have sub : i-2^k < width k := by omega
    have sat := ok ⟨k,i-2^k,v (i-2^k),v (width k)⟩
      (in_tests.mpr ⟨Nat.lt_succ_self k,sub⟩)
    rw [← Nat.add_sub_of_le (show 2^k ≤ i by omega),right h sub,← q _ sub]
    exact check_iff.mp sat rfl rfl

theorem unsat (k) : Unsat (formula k) := by
  intro v m
  obtain ⟨a,u,r⟩ := checks_force (v := v) (k := k)
    (fun t p => m _ (List.mem_append_right _ (List.mem_map_of_mem p)))
  obtain ⟨i,h,ne⟩ := block_iff.mp (m (block k a)
    (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr u))))
  exact ne (r i h)

theorem active (m : i < width k) : Uses (formula k) i :=
  ⟨block k 0,List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (Nat.two_pow_pos k))),
    !(point k 0 i),m,rfl⟩

theorem common (u : a < 2^k) :
    Distance.Common (formula k) (point k a) (List.range (width k)) := by
  refine ⟨List.nodup_range,fun _ m => active (List.mem_range.mp m),?_⟩
  intro C c no i m
  rcases List.mem_append.mp c with r | r
  · obtain ⟨b,w,rfl⟩ := List.mem_map.mp r
    have e : a = b := Classical.byContradiction fun ne =>
      no (block_iff.mpr (separate u (List.mem_range.mp w) ne))
    exact ⟨List.mem_range.mp m,by rw [e]⟩
  obtain ⟨t,w,rfl⟩ := List.mem_map.mp r
  exact False.elim (no (point_checks u w))

theorem required {r} (p : Refutes (formula k) r) :
    Distance.credit Nat.nextPowerOfTwo (width k) ≤ r :=
  (tariff (k := k) (fun _ m => common m)).lower p

/-- Extend an assignment by one bit and one layer of XORs. The mask
can introduce a single wrong output to make a check indispensable. -/
private def lift (k : Nat) (v : Assignment) (b : Bool) (fault : Nat → Bool) : Assignment :=
  fun i => if i < width k then v i else if i = width k then b
    else v (i-2^k) ^^ b ^^ fault (i-2^k)

private theorem lift_old {f} (h : i < width k) : lift k v b f i = v i := by
  simp [lift,h]

private theorem lift_bit {f} : lift k v b f (width k) = b := by simp [lift]

private theorem lift_new {f} :
    lift k v b f (2^k+i) = (v i ^^ b ^^ f i) := by
  have := width_add k
  simp [lift,show ¬ 2^k+i < width k by omega,show 2^k+i ≠ width k by omega]

private theorem preserve {f} (m : t ∈ tests k) :
    Sat (lift k v b f) t.check ↔ Sat v t.check := by
  constructor <;> rintro ⟨l,p,q⟩
  · exact ⟨l,p,by rwa [lift_old (test_bound m _ p)] at q⟩
  exact ⟨l,p,by rwa [lift_old (test_bound m _ p)]⟩

private theorem private_test (m : t ∈ tests k) :
    ∃ v, ¬ Sat v t.check ∧ ∀ s ∈ tests k, s ≠ t → Sat v s.check := by
  induction k with
  | zero => simp [tests] at m
  | succ k ih =>
    obtain ⟨lt,p⟩ := in_tests.mp m
    by_cases small : t.level < k
    · have h : t ∈ tests k := in_tests.mpr ⟨small,p⟩
      obtain ⟨v,u,r⟩ := ih h
      refine ⟨lift k v false (fun _ => false),fun sat => u ((preserve h).mp sat),?_⟩
      intro s n ne
      rcases List.mem_append.mp n with g | g
      · exact (preserve g).mpr (r _ g ne)
      obtain ⟨i,q,y⟩ := List.mem_flatMap.mp g
      obtain ⟨l,j,a,b⟩ := s
      obtain ⟨rfl,rfl⟩ := in_four.mp y
      rw [check_iff,lift_old (List.mem_range.mp q),lift_bit,lift_new]
      intro x w
      rw [Bool.xor_false,← x,← w]
    obtain ⟨j,i,a,b⟩ := t
    change j < k+1 at lt
    change ¬ j < k at small
    have e : j = k := by omega
    subst j
    obtain ⟨x,u,y⟩ := onto p a
    refine ⟨lift k (point k x) b (fun w => decide (w = i)),?_,?_⟩
    · rw [check_iff,lift_old p,lift_bit,lift_new]
      simp [y]
    intro s n ne
    rcases List.mem_append.mp n with g | g
    · exact (preserve g).mpr (point_checks u g)
    obtain ⟨j,q,z⟩ := List.mem_flatMap.mp g
    obtain ⟨l,r,c,d⟩ := s
    obtain ⟨rfl,rfl⟩ := in_four.mp z
    rw [check_iff,lift_old (List.mem_range.mp q),lift_bit,lift_new]
    intro w h
    have diff : r ≠ i := by
      intro eq
      subst r
      exact ne (by rw [← h,← w,y])
    simp [diff,w,h]

private theorem bad_block (u : a < 2^k) (m : t ∈ tests k) (bad : ¬ Sat v t.check) :
    Sat v (block k a) := by
  obtain ⟨l,p,q⟩ := point_checks u m
  exact block_iff.mpr ⟨l.1,test_bound m _ p,fun e => bad ⟨l,p,e.trans q⟩⟩

/-- Each exclusion is witnessed by its own codeword. Each XOR check
has a witness that makes precisely its output wrong, then computes
all higher layers correctly. -/
theorem eligible (k : Nat) : Eligible (width k) (count k) (formula k) := by
  let w (t : Test) := if m : t ∈ tests k then choose (private_test m) else fun _ => false
  let W := (List.range (2^k)).map (point k) ++ (tests k).map w
  have spec (t) (m : t ∈ tests k) :
      ¬ Sat (w t) t.check ∧ ∀ s ∈ tests k, s ≠ t → Sat (w t) s.check := by
    simpa [w,m] using choose_spec (private_test m)
  have bound : Bounded (formula k) (width k) := by
    rintro i ⟨C,c,b,h⟩
    rcases List.mem_append.mp c with r | r
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp r
      exact h.1
    obtain ⟨t,m,rfl⟩ := List.mem_map.mp r
    exact test_bound m _ h
  have len : W.length = count k := by simpa [W,formula] using size k
  apply Eligible.of_packing (W := W) bound (fun _ m => active m) (size k) (unsat k) _ len
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
  · apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro x y m n ne C c
    rcases List.mem_append.mp c with r | r
    · obtain ⟨a,u,rfl⟩ := List.mem_map.mp r
      have diff {z} (h : z ∈ List.range (2^k)) (e : z ≠ a) : Sat (point k z) (block k a) :=
        block_iff.mpr (separate (List.mem_range.mp h) (List.mem_range.mp u) e)
      by_cases h : x = a
      · subst a; exact Or.inr (diff n (Ne.symm ne))
      exact Or.inl (diff m h)
    obtain ⟨t,u,rfl⟩ := List.mem_map.mp r
    exact Or.inl (point_checks (List.mem_range.mp m) u)
  · apply List.Pairwise.imp_of_mem _ (nd k)
    intro x y m n ne C c
    rcases List.mem_append.mp c with r | r
    · obtain ⟨a,u,rfl⟩ := List.mem_map.mp r
      exact Or.inl (bad_block (List.mem_range.mp u) m (spec _ m).1)
    obtain ⟨t,u,rfl⟩ := List.mem_map.mp r
    by_cases h : t = x
    · subst t; exact Or.inr ((spec y n).2 _ u ne)
    exact Or.inl ((spec x m).2 _ u h)
  intro x m y n C c
  obtain ⟨a,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨t,g,rfl⟩ := List.mem_map.mp n
  rcases List.mem_append.mp c with r | r
  · obtain ⟨b,s,rfl⟩ := List.mem_map.mp r
    exact Or.inr (bad_block (List.mem_range.mp s) g (spec _ g).1)
  obtain ⟨j,s,rfl⟩ := List.mem_map.mp r
  exact Or.inl (point_checks (List.mem_range.mp u) s)

end Beavers.Simplex
