import Beavers.Certificate

/-! A prefix checker for five variables. An additional resolution is
checked where the nine-point certificate is too strong. -/
namespace Beavers.Certificate.Prefix

def emit (c d : Nat) (tail : List Nat) : List Nat :=
  let u := c ||| d
  let v := u &&& (u >>> 1) &&& 341
  if v == 0 || (v &&& (v-1)) != 0 then tail else (u ^^^ (v*3)) :: tail

def newMoves (c : Nat) (L tail : List Nat) := L.foldr (emit c) tail

def allMoves : List Nat → List Nat
  | [] => []
  | c :: L => newMoves c L (allMoves L)

def fallback (db size : Nat) (L moves : List Nat) : Bool :=
  let mask := L.foldr (fun c m => m &&& lookup db size c) (2^size-1)
  mask != 0 && moves.all (fun r => mask &&& lookup db size r != 0)

/-- Process the possible first lines in order. A line already considered
can be omitted below another choice, since it could have been derived
first, at exactly the same total cost. -/
def visit (f : Nat → List Nat → Bool) : List Nat → Bool
  | [] => true
  | c :: tail => f c tail && visit f tail

def test (db size db' size' : Nat) (L moves : List Nat) (mask : Nat) (d : Nat) : Bool :=
  match d with
  | 0 => mask != 0 || fallback db' size' L moves
  | t+1 => mask != 0 && visit (fun r tail =>
      test db size db' size' (r :: L) (newMoves r L tail)
        (mask &&& lookup db size r) t) moves

def Clean (C : Clause) := ¬ ∃ i, C (i,true) ∧ C (i,false)

private theorem unique {c d i}
    (p : decode 5 c (i,true)) (q : decode 5 d (i,false))
    (ok : Clean (resolve (decode 5 c) (decode 5 d) i)) :
    (c ||| d) &&& ((c ||| d) >>> 1) &&& 341 = 2^(2*i) := by
  have pat : ∀ j ∈ List.range 10, (341 : Nat).testBit j = decide (j = 2*(j/2)) := by decide
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow]
  by_cases t : j < 10
  · rw [pat j (List.mem_range.mpr t)]
    by_cases h : j = 2*(j/2)
    · let k := j/2
      have hk : k < 5 := by unfold k; omega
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
  have f : (341 : Nat).testBit j = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 341 < 2^10)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [f,show 2*i ≠ j by omega]

private theorem emit_ok {c d i} (a : Clean (decode 5 c)) (b : Clean (decode 5 d))
    (p : decode 5 c (i,true)) (q : decode 5 d (i,false))
    (ok : Clean (resolve (decode 5 c) (decode 5 d) i)) (tail) :
    combine c d i ∈ emit c d tail := by
  have g : ∀ i ∈ List.range 5, (2^(2*i) : Nat) ≠ 0 ∧
      2^(2*i) &&& (2^(2*i)-1) = 0 ∧ 2^(2*i)*3 = (2^(2*i) ^^^ 2^(2*i+1)) := by decide
  obtain ⟨ne,and,eq⟩ := g i (List.mem_range.mpr p.1)
  simp only [emit,unique p q ok,and,eq,beq_eq_false_iff_ne.mpr ne, bne_self_eq_false,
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

def Good (L : List Nat) := ∀ c ∈ L, Clean (decode 5 c)
def Legal (L : List Nat) (x : Nat) :=
  ∃ c ∈ L, ∃ d ∈ L, ∃ i, decode 5 c (i,true) ∧ decode 5 d (i,false) ∧
    Clean (resolve (decode 5 c) (decode 5 d) i) ∧ x = combine c d i

private theorem old {x L t} (c) (m : x ∈ t) : x ∈ newMoves c L t := by
  induction L with
  | nil => exact m
  | cons d L ih => simp only [newMoves,List.foldr_cons,emit]; split <;> simp [newMoves] at ih ⊢ <;> simp [ih]

private theorem at_pair {c d L x} (m : d ∈ L) (a : ∀ t, x ∈ emit c d t) (t) :
    x ∈ newMoves c L t := by
  induction L with
  | nil => simp at m
  | cons j L ih =>
    rcases List.mem_cons.mp m with rfl | m₀
    · exact a _
    · have h := ih m₀
      simp only [newMoves,List.foldr_cons,emit] at h ⊢
      split <;> simp [h]

private theorem cases_legal {L x r} (g : Good (r :: L)) (a : Legal (r :: L) x)
    (tail) : x ∈ newMoves r L tail ∨ Legal L x := by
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
      have e : emit d c t = emit c d t := by unfold emit; rw [Nat.or_comm d c]
      rw [e]
      exact emit_ok b h p q z t
    · exact Or.inr ⟨c,m₀,d,n,i,p,q,z,rfl⟩

theorem all_moves {L x} (g : Good L) (a : Legal L x) : x ∈ allMoves L := by
  induction L with
  | nil => simp [Legal] at a
  | cons r L ih =>
    rcases cases_legal g a (allMoves L) with m | m
    · exact m
    · exact old _ (ih (fun c m => g c (List.mem_cons_of_mem _ m)) m)

private theorem legal_info {L x} (a : Legal L x) (h : ∀ c ∈ L, c < 1024) :
    x < 1024 ∧ Clean (decode 5 x) ∧
    Derive (L.map (decode 5)) ((x :: L).map (decode 5)) 1 0 := by
  obtain ⟨c,m,d,n,i,p,q,z,rfl⟩ := a
  have hi := p.1
  have lt : combine c d i < 2^10 := Nat.or_lt_two_pow
    (Nat.xor_lt_two_pow (h c m) (Nat.pow_lt_pow_right (by decide) (by omega)))
    (Nat.xor_lt_two_pow (h d n) (Nat.pow_lt_pow_right (by decide) (by omega)))
  rw [List.map_cons,combine_eq p q]
  exact ⟨lt,z,Derive.start.res (List.mem_map_of_mem m) (List.mem_map_of_mem n) p q⟩

def Cheap (F : CNF) (k : Nat) := ∃ G r, Derive F G r 0 ∧ empty ∈ G ∧ r < k

def Active (L : List Nat) (k x : Nat) :=
  Legal L x ∧ x ∉ L ∧ Cheap ((x :: L).map (decode 5)) k

def Ready (L moves : List Nat) (k : Nat) := ∀ x, Active L k x → x ∈ moves

private theorem cannot {L k} (h : Strong L k) : ¬ Cheap L k := by
  rintro ⟨G,r,t,s,u⟩
  obtain ⟨W,w,pk,e,q,p⟩ := h
  subst k
  exact Nat.not_lt_of_le (tight_lower pk q p t s) u

private theorem first {L k j} (h : Strong (L.map (decode 5)) j) (hj : 0 < j)
    (a : Cheap (L.map (decode 5)) (k+1)) : ∃ x, Active L k x := by
  obtain ⟨G,r,t,s,u⟩ := a
  induction r using Nat.strongRecOn generalizing G with
  | ind r ih =>
    have pos : 0 < r := by
      apply Nat.lt_of_not_ge
      intro e
      exact cannot h ⟨G,r,t,s,by omega⟩
    obtain ⟨C,hc,D,hd,i,p,q,f⟩ := t.first pos
    by_cases ok : Clean (resolve C D i)
    · obtain ⟨c,m,rfl⟩ := List.mem_map.mp hc
      obtain ⟨d,n,rfl⟩ := List.mem_map.mp hd
      by_cases dup : combine c d i ∈ L
      · have sub : resolve (decode 5 c) (decode 5 d) i :: L.map (decode 5) ⊆ L.map (decode 5) := by
          rw [← combine_eq p q]
          exact List.cons_subset.mpr ⟨List.mem_map_of_mem dup,List.Subset.refl _⟩
        obtain ⟨H,d,w⟩ := f.weaken sub
        exact ih (r-1) (by omega) H d (w s) (by omega)
      refine ⟨_,⟨c,m,d,n,i,p,q,ok,rfl⟩,dup,G,r-1,?_,s,by omega⟩
      rw [List.map_cons,combine_eq p q]; exact f
    · obtain ⟨H,w,R,d,m,t,b⟩ := drop_taut f s (Classical.byContradiction ok)
      have e : R = empty := funext fun l => propext ⟨t l,False.elim⟩
      exact ih w (by omega) H d (e ▸ m) (by omega)

private theorem next_ready {L x moves k}
    (der : Derive (L.map (decode 5)) ((x :: L).map (decode 5)) 1 0)
    (g : Good (x :: L)) (ready : Ready L (x :: moves) (k+1)) :
    Ready (x :: L) (newMoves x L moves) k := by
  intro y a
  rcases cases_legal g a.1 moves with m | m
  · exact m
  obtain ⟨legal,fresh,H,r,t,p,u⟩ := a
  simp at fresh
  have cheap : Cheap ((y :: L).map (decode 5)) (k+1) := by
    obtain ⟨G,d,s⟩ := der.weaken (H := (y :: L).map (decode 5)) (by simp)
    have sub : (y :: x :: L).map (decode 5) ⊆ G :=
      List.cons_subset.mpr ⟨d.subset List.mem_cons_self,s⟩
    obtain ⟨J,f,v⟩ := t.weaken sub
    exact ⟨J,1+r,d.trans f,v p,by omega⟩
  exact old _ ((List.mem_cons.mp (ready y ⟨m,fresh.2,cheap⟩)).resolve_left fresh.1)

private theorem step {db size L mask c} (inv : Matches 5 db size L mask) (b : c < 1024) :
    Matches 5 db size (c :: L) (mask &&& lookup db size c) := by
  intro x m
  rcases List.mem_cons.mp m with rfl | m
  · exact ⟨b,fun _ e => by rw [Nat.testBit_and,Bool.and_eq_true] at e; exact e.2⟩
  · exact ⟨(inv x m).1,fun j e => (inv x m).2 j (by
      rw [Nat.testBit_and,Bool.and_eq_true] at e; exact e.1)⟩

private theorem reserve {db W L moves} (tab : Trusted 5 db W 8)
    (b : ∀ c ∈ L, c < 1024) (ready : Ready L moves 8)
    (ok : fallback db W.length L moves) : ¬ Cheap (L.map (decode 5)) 9 := by
  let f := fun c m => m &&& lookup db W.length c
  let mask := L.foldr f (2^W.length-1)
  have aux (M : List Nat) (a : ∀ c ∈ M, c < 1024) :
      M.foldr f (2^W.length-1) < 2^W.length ∧ Matches 5 db W.length M (M.foldr f (2^W.length-1)) := by
    induction M with
    | nil =>
      have := Nat.two_pow_pos W.length
      exact ⟨show 2^W.length - 1 < 2^W.length by omega,by simp [Matches]⟩
    | cons c M ih =>
      have h := ih (fun x m => a x (List.mem_cons_of_mem _ m))
      exact ⟨Nat.lt_of_le_of_lt Nat.and_le_left h.1,step h.2 (a c List.mem_cons_self)⟩
  have inv := aux L b
  have h := Bool.and_eq_true_iff.mp ok
  have pk := tab.strong inv.1 inv.2 (bne_iff_ne.mp h.1)
  intro cheap
  obtain ⟨x,a⟩ := first (k := 8) pk (by decide) cheap
  have nz : mask &&& lookup db W.length x ≠ 0 :=
    bne_iff_ne.mp (List.all_eq_true.mp h.2 x (ready x a))
  exact cannot (tab.strong (Nat.lt_of_le_of_lt Nat.and_le_left inv.1)
    (step inv.2 (legal_info a.1 b).1) nz) a.2.2

theorem sound {db W db' W' L moves mask d} (tab : Trusted 5 db W 9) (tab' : Trusted 5 db' W' 8)
    (good : Good L) (ready : Ready L moves (8+d))
    (bound : mask < 2^W.length) (inv : Matches 5 db W.length L mask)
    (h : test db W.length db' W'.length L moves mask d) :
    ¬ Cheap (L.map (decode 5)) (9+d) := by
  induction d generalizing L moves mask with
  | zero =>
    rw [test,Bool.or_eq_true] at h
    rcases h with nz | f
    · exact cannot (tab.strong bound inv (bne_iff_ne.mp nz))
    · exact reserve tab' (fun c m => (inv c m).1) ready f
  | succ d ih =>
    rw [test,Bool.and_eq_true] at h
    obtain ⟨nz,v⟩ := h
    intro cheap
    have pk := tab.strong bound inv (bne_iff_ne.mp nz)
    obtain ⟨x,a⟩ := first (k := 9+d) pk (by decide) cheap
    rw [show 8+(d+1) = 9+d by omega] at ready
    induction moves with
    | nil => exact List.not_mem_nil (ready x a)
    | cons y moves rec =>
      rw [visit,Bool.and_eq_true] at v
      by_cases act : Active L (9+d) y
      · obtain ⟨lt,clean,der⟩ := legal_info act.1 (fun c m => (inv c m).1)
        have g : Good (y :: L) := by
          intro c m
          rcases List.mem_cons.mp m with rfl | m
          · exact clean
          · exact good c m
        rw [show 9+d = 8+d+1 by omega] at ready
        exact ih g (next_ready der g ready) (Nat.lt_of_le_of_lt Nat.and_le_left bound)
          (step inv lt) v.1 act.2.2
      · refine rec ?_ v.2
        intro z u
        exact (List.mem_cons.mp (ready z u)).resolve_left (by rintro rfl; contradiction)

end Beavers.Certificate.Prefix
