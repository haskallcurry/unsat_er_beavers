import Beavers.Rank
import Beavers.Number

namespace Beavers
theorem Derive.first {F G r} (d : Derive F G r 0) (pos : 0 < r) :
    ∃ C ∈ F, ∃ D ∈ F, ∃ i, C (i,true) ∧ D (i,false) ∧
      Derive (resolve C D i :: F) G (r-1) 0 := by
  generalize he : 0 = e at d
  induction d with
  | start => contradiction
  | @res H k e C D i prev c b p q ih =>
    subst e
    cases k with
    | zero =>
      cases prev
      exact ⟨C,c,D,b,i,p,q,.start⟩
    | succ k =>
      obtain ⟨X,x,Y,y,j,u,v,t⟩ := ih (by omega) rfl
      exact ⟨X,x,Y,y,j,u,v,t.res c b p q⟩
  | ext => contradiction

def Strong (F : CNF) (k : Nat) :=
  ∃ W w, Packing F W ∧ W.length = k ∧ Weight F w ∧ k < w empty

namespace Certificate
/-! Clauses and assignments on N variables are encoded by 2N bits.
Bit 2i represents the negative literal, bit 2i+1 the positive literal. -/

def value (x : Nat) : Assignment := fun i => x.testBit (2*i+1)
def valid (N x : Nat) : Prop := ∀ i ∈ List.range N, x.testBit (2*i) ≠ x.testBit (2*i+1)
instance (N x) : Decidable (valid N x) := by unfold valid; infer_instance

private theorem index_inj {x y} : index x = index y ↔ x = y := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  cases a <;> cases b <;> simp [index] <;> omega

def combine (c d i : Nat) := (c ^^^ 2^(2*i+1)) ||| (d ^^^ 2^(2*i))

theorem combine_eq {N c d i} (p : decode N c (i,true)) (q : decode N d (i,false)) :
    decode N (combine c d i) = resolve (decode N c) (decode N d) i := by
  have y : index (i,false) = 2*i := rfl
  funext l
  simp only [decode,combine,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow,← y,
    index_inj,show index (i,false)+1 = index (i,true) from rfl,resolve]
  by_cases a : l = (i,true)
  · subst l; simp [p.2]
  by_cases b : l = (i,false)
  · subst l; simp [q.2]
  simp [a,b,Ne.symm a,Ne.symm b,and_or_left]

theorem bit_exists {x n : Nat} (h : x ≠ 0) (b : x < 2^n) :
    ∃ i ∈ List.range n, x.testBit i = true := by
  apply Classical.byContradiction
  intro no
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  have f : x.testBit i = false := by
    by_cases hi : i < n
    · exact Bool.eq_false_iff.mpr (fun p => no ⟨i,List.mem_range.mpr hi,p⟩)
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [f]

theorem hit {N x c : Nat} (a : valid N x) (b : c < (2^(2*N))) (t : x &&& c ≠ 0) : Sat (value x) (decode N c) := by
  obtain ⟨j,m,p⟩ := bit_exists (n := 2*N) t (Nat.and_lt_two_pow _ b)
  rw [Nat.testBit_and,Bool.and_eq_true] at p
  have hi := List.mem_range.mp m
  have e : j/2 < N := by omega
  by_cases h : j = 2*(j/2)
  · have ne := a (j/2) (List.mem_range.mpr e)
    refine ⟨(j/2,false),⟨e,?_⟩,?_⟩
    · change c.testBit (2*(j/2)) = true
      rw [← h]; exact p.2
    · change x.testBit (2*(j/2)+1) = false
      rw [← h,p.1] at ne; rw [← h]
      exact Bool.eq_false_iff.mpr (Ne.symm ne)
  · have eq : 2*(j/2)+1 = j := by omega
    refine ⟨(j/2,true),⟨e,?_⟩,?_⟩
    · change c.testBit (2*(j/2)+1) = true
      rw [eq]; exact p.2
    · change x.testBit (2*(j/2)+1) = true
      rw [eq]; exact p.1

def safe (w : List Nat) (c : Nat) : Bool :=
  (w.filter fun x => x &&& c == 0).length ≤ 1

theorem safe_sound {N w c} (b : c < (2^(2*N))) (ok : ∀ x ∈ w, valid N x) (h : safe w c) :
    (w.map value).Pairwise (fun v u => Sat v (decode N c) ∨ Sat u (decode N c)) := by
  have t : (w.filter fun x => x &&& c == 0).Pairwise (fun _ _ => False) := by
    have le := of_decide_eq_true h
    generalize (w.filter fun x => x &&& c == 0) = T at le ⊢
    match T with
    | [] | [_] => simp
    | _ :: _ :: _ => simp at le
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.pairwise_filter.mp t)
  intro x y a d r
  by_cases u : x &&& c = 0
  · exact Or.inr (hit (ok y d) b (fun v => r (by simp [u]) (by simp [v])))
  · exact Or.inl (hit (ok x a) b u)

def lookup (db size c : Nat) := (db >>> (size*c)) % 2^size

def Trusted (N db : Nat) (W : List (List Nat × Nat)) (k : Nat) : Prop :=
  (∀ z ∈ W, z.1.length = k ∧ (∀ x ∈ z.1, valid N x) ∧ k < rank z.2 0 ∧ Admissible N z.2) ∧
  ∀ c ∈ List.range (2^(2*N)), ∀ j ∈ List.range W.length,
    (lookup db W.length c).testBit j → let z := W[j]?.getD ([],0)
    safe z.1 c ∧ rank z.2 c ≤ 1

instance (N db W k) : Decidable (Trusted N db W k) := by unfold Trusted; infer_instance

def Matches (N db size : Nat) (L : List Nat) (mask : Nat) : Prop :=
  ∀ c ∈ L, c < (2^(2*N)) ∧ ∀ j, mask.testBit j → (lookup db size c).testBit j

theorem Trusted.strong {N db W k L mask} (tab : Trusted N db W k)
    (bound : mask < 2^W.length) (inv : Matches N db W.length L mask)
    (some : mask ≠ 0) : Strong (L.map (decode N)) k := by
  obtain ⟨j,m,t⟩ := bit_exists some bound
  let Z := W[j]?.getD ([],0)
  let V := Z.1
  have mem : Z ∈ W := by
    have l := List.mem_range.mp m
    simp [Z,List.getElem?_eq_getElem l]
  have ok := (tab.1 Z mem).2.2.2
  have info (c) (p : c ∈ L) : safe V c ∧ rank Z.2 c ≤ 1 :=
    tab.2 c (List.mem_range.mpr (inv c p).1) j m ((inv c p).2 _ t)
  have pk : Strong (L.map (decode N)) k := by
    have wh : Weight (L.map (decode N)) (weight N Z.2) := by
      refine ⟨?_,split_weight ok⟩
      intro C c
      obtain ⟨x,p,rfl⟩ := List.mem_map.mp c
      exact Nat.le_trans (decoded ok (inv x p).1) (info x p).2
    refine ⟨V.map value,weight N Z.2,?_,by simp [V,(tab.1 Z mem).1],wh,
      Nat.lt_of_lt_of_le (tab.1 Z mem).2.2.1 (weight_empty N _)⟩
    have each (c) (p : c ∈ L) :
        (V.map value).Pairwise (fun v w => Sat v (decode N c) ∨ Sat w (decode N c)) :=
      safe_sound (inv c p).1 (tab.1 Z mem).2.1 (info c p).1
    have all (T : List Assignment)
        (a : ∀ c ∈ L, T.Pairwise (fun v w => Sat v (decode N c) ∨ Sat w (decode N c))) :
        Packing (L.map (decode N)) T := by
      induction T with
      | nil => exact List.Pairwise.nil
      | cons v T ih =>
        apply List.pairwise_cons.mpr
        refine ⟨?_,ih fun c p => (List.pairwise_cons.mp (a c p)).2⟩
        intro w t C u
        obtain ⟨c,p,rfl⟩ := List.mem_map.mp u
        exact (List.pairwise_cons.mp (a c p)).1 w t
    exact all _ each
  exact pk

def join512 (lo hi : Nat) := lo ||| (hi <<< 512)

theorem bounded (inputs : List Nat) (N) : Bounded (inputs.map (decode N)) N := by
  rintro i ⟨C,c,b,p⟩
  obtain ⟨D,_,rfl⟩ := List.mem_map.mp c
  exact p.1

/-- A packing as large as the input gives a private assignment for
each clause. Check the variable count independently. -/
theorem eligible {N k} {inputs : List Nat} (pk : Strong (inputs.map (decode N)) k)
    (len : inputs.length = k) (u : Unsat (inputs.map (decode N)))
    (active : ∀ i ∈ List.range N, ∃ c ∈ inputs, c.testBit (2*i+1)) :
    Eligible N inputs.length (inputs.map (decode N)) := by
  obtain ⟨W,_,w,e,_⟩ := pk
  apply Eligible.of_packing (bounded inputs _) _ (List.length_map _) u w (e.trans len.symm)
  intro i hi
  obtain ⟨c,m,p⟩ := active i (List.mem_range.mpr hi)
  exact ⟨_,List.mem_map_of_mem m,true,hi,p⟩

end Certificate
end Beavers
