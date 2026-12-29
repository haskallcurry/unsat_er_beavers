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

def Survives (F : CNF) (k : Nat) : Nat → Prop
  | 0 => Strong F k
  | d+1 => Strong F k ∧ ∀ C ∈ F, ∀ D ∈ F, ∀ i, C (i,true) → D (i,false) →
      Survives (resolve C D i :: F) k d

theorem Survives.strong {F k d} (s : Survives F k d) : Strong F k := by
  cases d
  · exact s
  · exact s.1

theorem Survives.ordinary {F k d G r} (s : Survives F k d) (hk : 2 ≤ k)
    (t : Derive F G r 0) (a : empty ∈ G) : k+d ≤ r := by
  induction d generalizing F r with
  | zero =>
    obtain ⟨W,w,p,e,h,l⟩ := s.strong
    rw [← e] at l ⊢
    exact tight_lower p h l t a
  | succ d ih =>
    obtain ⟨W,_,p,e,_⟩ := s.strong
    have := p.lower t a
    obtain ⟨C,c,D,b,i,g,q,f⟩ := t.first (by omega)
    have := ih (s.2 C c D b i g q) f
    omega

theorem Survives.lower {F k d j} (s : Survives F k d) (hk : 2 ≤ k) (hd : d ≤ 3)
    (p : Refutes F j) : k+d ≤ j := by
  obtain ⟨W,_,a,w,_⟩ := s.strong
  rcases ordinary_or_overhead p a with ⟨G,r,t,b,l⟩ | h
  · exact Nat.le_trans (s.ordinary hk t b) l
  · omega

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

/-- The mask records indices of packings still valid after all lines
so far. At every legal next resolution intersect with the new mask. -/
def verify (db size : Nat) (L : List Nat) (mask : Nat) (d : Nat) : Bool :=
  (mask != 0) &&
  match d with
  | 0 => true
  | t+1 => [0,1,2,3].all fun i => L.all fun c =>
      !c.testBit (2*i+1) || L.all fun b =>
      !b.testBit (2*i) ||
        let r := combine c b i
        verify db size (r :: L) (mask &&& lookup db size r) t

theorem verify_sound {db W k L mask d} (tab : Trusted 4 db W k)
    (bound : mask < 2^W.length)
    (inv : ∀ c ∈ L, c < 256 ∧ ∀ j, mask.testBit j → (lookup db W.length c).testBit j)
    (h : verify db W.length L mask d) : Survives (L.map (decode 4)) k d := by
  induction d generalizing L mask
  all_goals
    rw [verify,Bool.and_eq_true] at h
    have pk := tab.strong bound inv (bne_iff_ne.mp h.1)
    first | exact pk | skip
  rename_i t' ih
  refine ⟨pk,?_⟩
  intro C c D b i p q
  obtain ⟨X,x,rfl⟩ := List.mem_map.mp c
  obtain ⟨Y,y,rfl⟩ := List.mem_map.mp b
  have hi := p.1
  have im : i ∈ [0,1,2,3] := by simp; omega
  have a := List.all_eq_true.mp (List.all_eq_true.mp h.2 i im) X x
  have cp : X.testBit (2*i+1) = true := p.2
  have dq : Y.testBit (2*i) = true := q.2
  simp only [cp,Bool.not_true,Bool.false_or] at a
  have g := List.all_eq_true.mp a Y y
  simp only [dq,Bool.not_true,Bool.false_or] at g
  have lt : combine X Y i < 2^8 := Nat.or_lt_two_pow
    (Nat.xor_lt_two_pow (inv X x).1 (Nat.pow_lt_pow_right (by decide) (by omega)))
    (Nat.xor_lt_two_pow (inv Y y).1 (Nat.pow_lt_pow_right (by decide) (by omega)))
  have aux := ih (L := combine X Y i :: L) (mask := mask &&& lookup db W.length (combine X Y i))
    (Nat.lt_of_le_of_lt Nat.and_le_left bound) (by
      intro c m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨lt,fun _ e => by rw [Nat.testBit_and,Bool.and_eq_true] at e; exact e.2⟩
      · refine ⟨(inv c m).1,fun j e => (inv c m).2 j ?_⟩
        rw [Nat.testBit_and,Bool.and_eq_true] at e
        exact e.1) g
  simpa only [List.map_cons,combine_eq p q] using aux

def join512 (lo hi : Nat) := lo ||| (hi <<< 512)

def Covers (inputs : List Nat) : Prop :=
  ∀ a b c d : Bool, ∃ x ∈ inputs, ∀ i ∈ List.range 4,
    x.testBit (index (i,[a,b,c,d][i]?.getD false)) = false

instance (inputs) : Decidable (Covers inputs) := by unfold Covers; infer_instance

theorem bounded (inputs : List Nat) (N) : Bounded (inputs.map (decode N)) N := by
  rintro i ⟨C,c,b,p⟩
  obtain ⟨D,_,rfl⟩ := List.mem_map.mp c
  exact p.1

theorem unsat {inputs} (t : Covers inputs) : Unsat (inputs.map (decode 4)) := by
  intro v m
  obtain ⟨x,p,h⟩ := t (v 0) (v 1) (v 2) (v 3)
  obtain ⟨⟨i,z⟩,⟨hi,q⟩,e⟩ := m (decode 4 x) (List.mem_map_of_mem p)
  change i < 4 at hi
  change v i = z at e
  subst z
  have eq : [v 0,v 1,v 2,v 3][i]?.getD false = v i := by
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | _+4 => omega
  have f := h i (List.mem_range.mpr hi)
  rw [eq] at f
  exact Bool.noConfusion (q.symm.trans f)

/-- Check the witnesses and the resolution prefixes independently. -/
theorem certify {db samples k d inputs}
    (good : Trusted 4 db samples k)
    (test : verify db samples.length inputs (2^samples.length-1) d)
    (start : ∀ x ∈ inputs, x < 256 ∧ lookup db samples.length x = 2^samples.length-1)
    (cover : Covers inputs) (hk : 2 ≤ k) (hd : d ≤ 3) : k+d ≤ B 4 inputs.length := by
  have pos := Nat.two_pow_pos samples.length
  have seq : Survives (inputs.map (decode 4)) k d := by
    apply verify_sound (mask := 2^samples.length-1) good (by omega) _ test
    intro c m
    obtain ⟨le,eq⟩ := start c m
    exact ⟨le,by rw [eq]; simp⟩
  exact seq.lower hk hd ((B_spec 4 inputs.length).1 _ ⟨bounded inputs _,by simp,unsat cover⟩)

end Certificate
end Beavers
