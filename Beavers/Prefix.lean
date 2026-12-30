import Beavers.GateSplit
import Beavers.Certificate

/-! A prefix checker for ordinary resolution. If there is no packing of
k+1 points, check one more resolution with k points. This can be iterated
for the few branches where several smaller certificates are needed. -/
namespace Beavers.Certificate.Prefix

def evenMask : Nat → Nat
  | 0 => 0
  | n+1 => evenMask n ||| (2^(2*n))

private theorem evenMask_bit (n j : Nat) :
    (evenMask n).testBit j = decide (j < 2*n ∧ j = 2*(j/2)) := by
  induction n with
  | zero => simp [evenMask]
  | succ n ih =>
    rw [evenMask,Nat.testBit_or,ih,Nat.testBit_two_pow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    omega

def emit (N c d : Nat) (tail : List Nat) : List Nat :=
  let u := c ||| d
  let v := u &&& (u >>> 1) &&& evenMask N
  if v == 0 || (v &&& (v-1)) != 0 then tail else (u ^^^ v ^^^ (v*2)) :: tail

def newMoves (N : Nat) (c : Nat) (L tail : List Nat) := L.foldr (emit N c) tail

def allMoves (N : Nat) : List Nat → List Nat
  | [] => []
  | c :: L => newMoves N c L (allMoves N L)

def fallback (db size : Nat) (L moves : List Nat) : Bool :=
  let mask := L.foldr (fun c m => m &&& lookup db size c) (2^size-1)
  mask != 0 && moves.all (fun r => mask &&& lookup db size r != 0)

/-- Process the possible first lines in order. A line already considered
can be omitted below another choice, since it could have been derived
first, at exactly the same total cost. -/
def visit (f : Nat → List Nat → Bool) : List Nat → Bool
  | [] => true
  | c :: tail => f c tail && visit f tail

def testWith (N db size : Nat) (backup : List Nat → List Nat → Bool) (L moves : List Nat) (mask : Nat) (d : Nat) : Bool :=
  match d with
  | 0 => mask != 0 || backup L moves
  | t+1 => (mask != 0 || L.all (· != 0)) && visit (fun r tail =>
      testWith N db size backup (r :: L) (newMoves N r L tail)
        (mask &&& lookup db size r) t) moves

def test (N db size db' size' : Nat) :=
  testWith N db size (fallback db' size')

/-- Recompute the mask in a new table and check one additional step. -/
def resume (N db size : Nat) (backup : List Nat → List Nat → Bool) (L moves : List Nat) : Bool :=
  testWith N db size backup L moves
    (L.foldr (fun c m => m &&& lookup db size c) (2^size-1)) 1

def Clean (C : Clause) := ¬ ∃ i, C (i,true) ∧ C (i,false)

variable {N : Nat}

private theorem unique {c d i}
    (p : decode N c (i,true)) (q : decode N d (i,false))
    (ok : Clean (resolve (decode N c) (decode N d) i)) :
    (c ||| d) &&& ((c ||| d) >>> 1) &&& evenMask N = 2^(2*i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow]
  rw [evenMask_bit]
  by_cases t : j < 2*N
  · simp only [t,true_and]
    by_cases h : j = 2*(j/2)
    · let k := j/2
      have hk : k < N := by unfold k; omega
      change j = 2*k at h
      by_cases eq : i = k
      · subst i
        have a : c.testBit (2*k+1) := p.2
        have b : d.testBit (2*k) := q.2
        rw [decide_eq_true (show j = 2*(j/2) from h),decide_eq_true h.symm,Bool.and_true]
        rw [h,Nat.add_comm 1]
        simp [Nat.testBit_or,a,b]
      · have ne : 2*i ≠ j := by omega
        rw [decide_eq_false ne]
        apply Bool.eq_false_iff.mpr
        intro hit
        rw [Bool.and_eq_true,Bool.and_eq_true,Nat.testBit_or,Nat.testBit_or,
          Bool.or_eq_true,Bool.or_eq_true] at hit
        have u : c.testBit (2*k) = true ∨ d.testBit (2*k) = true := h ▸ hit.1.1
        have v : c.testBit (2*k+1) = true ∨ d.testBit (2*k+1) = true := by
          rw [← h,Nat.add_comm]; exact hit.1.2
        apply ok
        refine ⟨k,?_,?_⟩
        · rcases v with v | v
          · exact Or.inl ⟨⟨hk,v⟩,by simp [Ne.symm eq]⟩
          · exact Or.inr ⟨⟨hk,v⟩,by simp⟩
        · rcases u with u | u
          · exact Or.inl ⟨⟨hk,u⟩,by simp⟩
          · exact Or.inr ⟨⟨hk,u⟩,by simp [Ne.symm eq]⟩
    · simp [h,show 2*i ≠ j by omega]
  have hi := p.1
  simp [t,show 2*i ≠ j by omega]

private theorem emit_ok {c d i} (a : Clean (decode N c)) (b : Clean (decode N d))
    (p : decode N c (i,true)) (q : decode N d (i,false))
    (ok : Clean (resolve (decode N c) (decode N d) i)) (tail) :
    combine c d i ∈ emit N c d tail := by
  have ne := Nat.ne_of_gt (Nat.two_pow_pos (2*i))
  have and : (2^(2*i) : Nat) &&& (2^(2*i)-1) = 0 := by
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]
  simp only [emit,unique p q ok,and,← Nat.pow_succ,beq_eq_false_iff_ne.mpr ne, bne_self_eq_false,
    Bool.false_or,Bool.false_eq_true,↓reduceIte]
  apply List.mem_cons.mpr
  left
  apply Nat.eq_of_testBit_eq
  intro j
  have u : c.testBit (2*i) = false := Bool.eq_false_iff.mpr fun t => a ⟨i,p,p.1,t⟩
  have v : d.testBit (2*i+1) = false := Bool.eq_false_iff.mpr fun t => b ⟨i,⟨q.1,t⟩,q⟩
  have x : c.testBit (2*i+1) = true := p.2
  have y : d.testBit (2*i) = true := q.2
  by_cases e : 2*i = j
  · subst j; simp [combine,Nat.testBit_or,Nat.testBit_xor,u,y]
  by_cases f : 2*i+1 = j
  · subst j; simp [combine,Nat.testBit_or,Nat.testBit_xor,v,x]
  simp [combine,Nat.testBit_or,Nat.testBit_xor,e,f]

def Good (N : Nat) (L : List Nat) := ∀ c ∈ L, Clean (decode N c)
def Legal (N : Nat) (L : List Nat) (x : Nat) :=
  ∃ c ∈ L, ∃ d ∈ L, ∃ i, decode N c (i,true) ∧ decode N d (i,false) ∧
    Clean (resolve (decode N c) (decode N d) i) ∧ x = combine c d i

private theorem old {x L t} (c) (m : x ∈ t) : x ∈ newMoves N c L t := by
  induction L with
  | nil => exact m
  | cons d L ih => simp only [newMoves,List.foldr_cons,emit]; split <;> simp [newMoves] at ih ⊢ <;> simp [ih]

private theorem at_pair {c d L x} (m : d ∈ L) (a : ∀ t, x ∈ emit N c d t) (t) :
    x ∈ newMoves N c L t := by
  induction L with
  | nil => simp at m
  | cons j L ih =>
    rcases List.mem_cons.mp m with rfl | m₀
    · exact a _
    · have h := ih m₀
      simp only [newMoves,List.foldr_cons,emit] at h ⊢
      split <;> simp [h]

private theorem cases_legal {L x r} (g : Good N (r :: L)) (a : Legal N (r :: L) x)
    (tail) : x ∈ newMoves N r L tail ∨ Legal N L x := by
  obtain ⟨c,m,d,n,i,p,q,z,rfl⟩ := a
  have b := g c m
  have h := g d n
  rcases List.mem_cons.mp m with rfl | m₀
  · rcases List.mem_cons.mp n with rfl | n
    · exact False.elim (b ⟨i,p,q⟩)
    · exact Or.inl (at_pair n (emit_ok b h p q z) tail)
  · rcases List.mem_cons.mp n with rfl | n
    · left
      apply at_pair m₀ _ tail
      intro t
      have e : emit N d c t = emit N c d t := by unfold emit; rw [Nat.or_comm d c]
      rw [e]
      exact emit_ok b h p q z t
    · exact Or.inr ⟨c,m₀,d,n,i,p,q,z,rfl⟩

theorem all_moves {L x} (g : Good N L) (a : Legal N L x) : x ∈ allMoves N L := by
  induction L with
  | nil => simp [Legal] at a
  | cons r L ih =>
    rcases cases_legal g a (allMoves N L) with m | m
    · exact m
    · exact old _ (ih (fun c m => g c (List.mem_cons_of_mem _ m)) m)

theorem legal_info {L x} (a : Legal N L x) (h : ∀ c ∈ L, c < 2^(2*N)) :
    x < 2^(2*N) ∧ Clean (decode N x) ∧
    Derive (L.map (decode N)) ((x :: L).map (decode N)) 1 0 := by
  obtain ⟨c,m,d,n,i,p,q,z,rfl⟩ := a
  have hi := p.1
  have lt : combine c d i < 2^(2*N) := Nat.or_lt_two_pow
    (Nat.xor_lt_two_pow (h c m) (Nat.pow_lt_pow_right (by decide) (by omega)))
    (Nat.xor_lt_two_pow (h d n) (Nat.pow_lt_pow_right (by decide) (by omega)))
  rw [List.map_cons,combine_eq p q]
  exact ⟨lt,z,Derive.start.res (List.mem_map_of_mem m) (List.mem_map_of_mem n) p q⟩

def Cheap (F : CNF) (k : Nat) := ∃ G r, Derive F G r 0 ∧ empty ∈ G ∧ r < k

def Active (N : Nat) (L : List Nat) (k x : Nat) :=
  Legal N L x ∧ x ∉ L ∧ Cheap ((x :: L).map (decode N)) k

def Ready (N : Nat) (L moves : List Nat) (k : Nat) := ∀ x, Active N L k x → x ∈ moves

theorem cannot {L k} (h : Strong L k) : ¬ Cheap L k := by
  rintro ⟨G,r,t,s,u⟩
  obtain ⟨W,w,pk,e,q,p⟩ := h
  subst k
  exact Nat.not_lt_of_le (tight_lower pk q p t s) u

theorem first {L k j} (h : ¬ Cheap (L.map (decode N)) j) (hj : 0 < j)
    (a : Cheap (L.map (decode N)) (k+1)) : ∃ x, Active N L k x := by
  obtain ⟨G,r,t,s,u⟩ := a
  induction r using Nat.strongRecOn generalizing G with
  | ind r ih =>
    have pos : 0 < r := by
      apply Nat.lt_of_not_ge
      intro e
      exact h ⟨G,r,t,s,by omega⟩
    obtain ⟨C,hc,D,hd,i,p,q,f⟩ := t.first pos
    by_cases ok : Clean (resolve C D i)
    · obtain ⟨c,m,rfl⟩ := List.mem_map.mp hc
      obtain ⟨d,n,rfl⟩ := List.mem_map.mp hd
      by_cases dup : combine c d i ∈ L
      · have sub : resolve (decode N c) (decode N d) i :: L.map (decode N) ⊆ L.map (decode N) := by
          rw [← combine_eq p q]
          exact List.cons_subset.mpr ⟨List.mem_map_of_mem dup,List.Subset.refl _⟩
        obtain ⟨H,d,w⟩ := f.weaken sub
        exact ih (r-1) (by omega) H d (w s) (by omega)
      refine ⟨_,⟨c,m,d,n,i,p,q,ok,rfl⟩,dup,G,r-1,?_,s,by omega⟩
      rw [List.map_cons,combine_eq p q]; exact f
    · obtain ⟨H,w,R,d,m,t,b⟩ := drop_taut f s (Classical.byContradiction ok)
      have e : R = empty := funext fun l => propext ⟨t l,False.elim⟩
      exact ih w (by omega) H d (e ▸ m) (by omega)

theorem next_ready {L x moves k}
    (der : Derive (L.map (decode N)) ((x :: L).map (decode N)) 1 0)
    (g : Good N (x :: L)) (ready : Ready N L (x :: moves) (k+1)) :
    Ready N (x :: L) (newMoves N x L moves) k := by
  intro y a
  rcases cases_legal g a.1 moves with m | m
  · exact m
  obtain ⟨legal,fresh,H,r,t,p,u⟩ := a
  simp at fresh
  have cheap : Cheap ((y :: L).map (decode N)) (k+1) := by
    obtain ⟨G,d,s⟩ := der.weaken (H := (y :: L).map (decode N)) (by simp)
    have sub : (y :: x :: L).map (decode N) ⊆ G :=
      List.cons_subset.mpr ⟨d.subset List.mem_cons_self,s⟩
    obtain ⟨J,f,v⟩ := t.weaken sub
    exact ⟨J,1+r,d.trans f,v p,by omega⟩
  exact old _ ((List.mem_cons.mp (ready y ⟨m,fresh.2,cheap⟩)).resolve_left fresh.1)

private theorem step {db size L mask c} (inv : Matches N db size L mask) (b : c < 2^(2*N)) :
    Matches N db size (c :: L) (mask &&& lookup db size c) := by
  intro x m
  rcases List.mem_cons.mp m with rfl | m
  · exact ⟨b,fun _ e => by rw [Nat.testBit_and,Bool.and_eq_true] at e; exact e.2⟩
  · exact ⟨(inv x m).1,fun j e => (inv x m).2 j (by
      rw [Nat.testBit_and,Bool.and_eq_true] at e; exact e.1)⟩

theorem mask_ok {db size L} (b : ∀ c ∈ L, c < 2^(2*N)) :
    let mask := L.foldr (fun c m => m &&& lookup db size c) (2^size-1)
    mask < 2^size ∧ Matches N db size L mask := by
  induction L with
  | nil =>
    have := Nat.two_pow_pos size
    exact ⟨show 2^size - 1 < 2^size by omega,by simp [Matches]⟩
  | cons c M ih =>
    have h := ih (fun x m => b x (List.mem_cons_of_mem _ m))
    exact ⟨Nat.lt_of_le_of_lt Nat.and_le_left h.1,step h.2 (b c List.mem_cons_self)⟩

theorem reserve {k db W L moves} (pos : 0 < k) (tab : Trusted N db W k)
    (b : ∀ c ∈ L, c < 2^(2*N)) (ready : Ready N L moves k)
    (ok : fallback db W.length L moves) : ¬ Cheap (L.map (decode N)) (k+1) := by
  let f := fun c m => m &&& lookup db W.length c
  let mask := L.foldr f (2^W.length-1)
  have inv := mask_ok (db := db) (size := W.length) b
  have h := Bool.and_eq_true_iff.mp ok
  have pk := tab.strong inv.1 inv.2 (bne_iff_ne.mp h.1)
  intro cheap
  obtain ⟨x,a⟩ := first (k := k) (cannot pk) pos cheap
  have nz : mask &&& lookup db W.length x ≠ 0 :=
    bne_iff_ne.mp (List.all_eq_true.mp h.2 x (ready x a))
  exact cannot (tab.strong (Nat.lt_of_le_of_lt Nat.and_le_left inv.1)
    (step inv.2 (legal_info a.1 b).1) nz) a.2.2

def Covers (N k : Nat) (backup : List Nat → List Nat → Bool) : Prop :=
  ∀ {L moves}, Good N L → Ready N L moves k → (∀ c ∈ L, c < 2^(2*N)) →
    backup L moves → ¬ Cheap (L.map (decode N)) (k+1)

theorem fallback_ok {k db W} (pos : 0 < k) (tab : Trusted N db W k) :
    Covers N k (fallback db W.length) := fun _ ready b t => reserve pos tab b ready t

theorem soundWith {k db W L moves mask d backup} (tab : Trusted N db W (k+1))
    (other : Covers N k backup)
    (good : Good N L) (ready : Ready N L moves (k+d))
    (bound : mask < 2^W.length) (inv : Matches N db W.length L mask)
    (h : testWith N db W.length backup L moves mask d) :
    ¬ Cheap (L.map (decode N)) (k+1+d) := by
  induction d generalizing L moves mask with
  | zero =>
    rw [testWith,Bool.or_eq_true] at h
    rcases h with nz | f
    · exact cannot (tab.strong bound inv (bne_iff_ne.mp nz))
    · exact other good ready (fun c m => (inv c m).1) f
  | succ d ih =>
    rw [testWith,Bool.and_eq_true] at h
    obtain ⟨nz,v⟩ := h
    intro cheap
    have no : ¬ Cheap (L.map (decode N)) 1 := by
      rintro ⟨G,r,t,s,u⟩
      rcases Bool.or_eq_true_iff.mp nz with a | all
      · exact cannot (tab.strong bound inv (bne_iff_ne.mp a)) ⟨G,r,t,s,by omega⟩
      have z : r = 0 := by omega
      subst r
      cases t
      obtain ⟨c,m,e⟩ := List.mem_map.mp s
      obtain ⟨i,p,b⟩ := bit_exists (bne_iff_ne.mp (List.all_eq_true.mp all c m)) (inv c m).1
      have hi := List.mem_range.mp p
      let l : Lit := (i/2,decide (i ≠ 2*(i/2)))
      have eq : index l = i := by
        by_cases f : i = 2*(i/2)
        · have z : ¬ i ≠ 2*(i/2) := fun n => n f
          simp only [l,index,decide_eq_false z,Bool.toNat_false,Nat.add_zero]; omega
        · simp only [l,index,decide_eq_true f,Bool.toNat_true]; omega
      have h : decode N c l := ⟨by change i/2 < N; omega,by rw [eq]; exact b⟩
      exact show empty l from e ▸ h
    obtain ⟨x,a⟩ := first (k := k+1+d) no (by decide) cheap
    rw [show k+(d+1) = k+1+d by omega] at ready
    induction moves with
    | nil => exact List.not_mem_nil (ready x a)
    | cons y moves rec =>
      rw [visit,Bool.and_eq_true] at v
      by_cases act : Active N L (k+1+d) y
      · obtain ⟨lt,clean,der⟩ := legal_info act.1 (fun c m => (inv c m).1)
        have g : Good N (y :: L) := by
          intro c m
          rcases List.mem_cons.mp m with rfl | m
          · exact clean
          · exact good c m
        rw [show k+1+d = k+d+1 by omega] at ready
        exact ih g (next_ready der g ready) (Nat.lt_of_le_of_lt Nat.and_le_left bound)
          (step inv lt) v.1 act.2.2
      · refine rec ?_ v.2
        intro z u
        exact (List.mem_cons.mp (ready z u)).resolve_left (by rintro rfl; contradiction)

theorem resume_ok {k db W backup} (tab : Trusted N db W (k+1)) (other : Covers N k backup) :
    Covers N (k+1) (resume N db W.length backup) := by
  intro L moves good ready b t
  have inv := mask_ok (db := db) (size := W.length) b
  exact soundWith (d := 1) tab other good ready inv.1 inv.2 t

theorem sound {k db W db' W' L moves mask d} (pos : 0 < k)
    (tab : Trusted N db W (k+1)) (tab' : Trusted N db' W' k)
    (good : Good N L) (ready : Ready N L moves (k+d))
    (bound : mask < 2^W.length) (inv : Matches N db W.length L mask)
    (h : test N db W.length db' W'.length L moves mask d) :
    ¬ Cheap (L.map (decode N)) (k+1+d) :=
  soundWith tab (fallback_ok pos tab') good ready bound inv h

def Input (N : Nat) (L : List Nat) : Prop :=
  (∀ c ∈ L, ∀ i ∈ List.range N, c.testBit (2*i+1) → c.testBit (2*i) = false) ∧
  (∀ i ∈ List.range N, ∃ c ∈ L, c.testBit (2*i+1)) ∧
  (∀ w ∈ Near.cube N, ∃ c ∈ L, ∀ i ∈ List.range N, c.testBit (index (i,w i)) = false)

instance (N L) : Decidable (Input N L) := by unfold Input; infer_instance

theorem covers {L} (ok : Input N L) : Unsat (L.map (decode N)) := by
  intro v m
  have ex (n : Nat) : ∃ w ∈ Near.cube n, ∀ i < n, w i = v i := by
    induction n with
    | zero => exact ⟨_,List.mem_cons_self,by simp⟩
    | succ n ih =>
      obtain ⟨w,p,q⟩ := ih
      refine ⟨setVar w n (v n),?_,?_⟩
      · rw [Near.cube]
        cases v n
        · exact List.mem_append_left _ (List.mem_map_of_mem p)
        · exact List.mem_append_right _ (List.mem_map_of_mem p)
      · intro i hi
        by_cases e : i = n
        · simp [e,setVar]
        simp [setVar,e,q i (by omega)]
  obtain ⟨w,p,q⟩ := ex N
  obtain ⟨c,a,b⟩ := ok.2.2 w p
  obtain ⟨⟨i,z⟩,⟨hi,t⟩,e⟩ := m (decode N c) (List.mem_map_of_mem a)
  change v i = z at e
  have f := b i (List.mem_range.mpr hi)
  rw [q i hi,e] at f
  exact Bool.noConfusion (t.symm.trans f)

theorem unused (N k) : Trusted N 0 [] k := by simp [Trusted]

/-- Transfer a short ordinary lower bound directly to signed ER.
A proof below m+4 is a tree after discarding redundant gates. At
most ten inputs permit one further step and one possible reuse. -/
theorem of_ordinary {F n m k} (e : Eligible n m F) (ordinary : ¬ Cheap F k)
    (small : k ≤ m+4 ∨ m ≤ 10 ∧ k ≤ m+5) : k ≤ B n m := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨G,r,j,d,a,le⟩ := (B_spec n m).1 _ e
  have p : Prove F empty (r+j) := by
    rcases small with small | ⟨few,small⟩
    · exact (TreeGate.ordinary e.toHard d a (by rw [e.size]; omega)).mono (by omega)
    exact TreeGate.through_ten e.toHard d a (by rw [e.size]; omega) (by rwa [e.size])
  obtain ⟨H,t,C,q,c,h,b⟩ := p
  have eq : C = empty := funext fun l => propext ⟨h l,False.elim⟩
  exact ordinary ⟨_,_,q,eq ▸ c,by omega⟩

/-- Independently check the input dimensions, minimality, ordinary
resolution prefixes and cost of any essential extension. -/
theorem certify {k db W db' W' L d}
    (tab : Trusted N db W (k+1)) (tab' : Trusted N db' W' k)
    (test : Prefix.test N db W.length db' W'.length L (allMoves N L) (2^W.length-1) d)
    (start : ∀ c ∈ L, c < 2^(2*N) ∧ lookup db W.length c = 2^W.length-1)
    (ok : Input N L) (len : L.length = k+1) (pos : 0 < k) (nonempty : W.length ≠ 0)
    (depth : d ≤ 4) :
    k+1+d ≤ B N L.length := by
  have bound : 2^W.length-1 < 2^W.length := by have := Nat.two_pow_pos W.length; omega
  have inv : Matches N db W.length L (2^W.length-1) := by
    intro c m
    exact ⟨(start c m).1,by rw [(start c m).2]; simp⟩
  have nz : 2^W.length-1 ≠ 0 := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 0 < W.length by omega)
    rw [Nat.pow_zero] at this; omega
  have pk := tab.strong bound inv nz
  have e := eligible pk len (covers ok) ok.2.1
  have good : Good N L := by
    rintro c m ⟨i,p,q⟩
    exact Bool.noConfusion (q.2.symm.trans (ok.1 c m i (List.mem_range.mpr p.1) p.2))
  have no := sound pos tab tab' good (fun _ a => all_moves good a.1) bound inv test
  exact of_ordinary e no (Or.inl (by omega))

end Beavers.Certificate.Prefix
