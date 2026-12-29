import Beavers.PackedRank

/-! Compact prefix certificates. A hint consists of a packing and a
list of clause codes. Every clause extending a listed code inherits its
weight bound and the packing. This allows the prefix search to use a
single bit set lookup instead of a search over hints. -/
namespace Beavers.Certificate.Packed

abbrev Hint := List Nat × List Nat

def samples (N : Nat) (H : List Hint) := H.map (fun h => (h.1,weights N h.2))

private def row (s j : Nat) (L : List Nat) :=
  L.foldr (fun c r => (1 <<< (s*c+j)) ||| r) 0

private def rows (s j : Nat) : List Hint → Nat
  | [] => 0
  | h :: t => row s j h.2 ||| rows s (j+1) t

private def grow (s n db i : Nat) :=
  db ||| ((db &&& absent s n i) <<< (s*2^i))

def database (N : Nat) (H : List Hint) :=
  (List.range (2*N)).foldl (grow H.length (2*N)) (rows H.length 0 H)

def verify (N k : Nat) (H : List Hint) : Bool :=
  H.all fun h =>
    let w := weights N h.2
    decide (h.1.length = k ∧ (∀ x ∈ h.1, valid N x) ∧ k < rank w 0) &&
      check N w && h.2.all (fun c => safe h.1 c && decide (rank w c ≤ 1))

variable {s c j a N k db : Nat}

private theorem row_bit {L} (x : a < s) (y : j < s)
    (b : (row s a L).testBit (s*c+j)) : a = j ∧ c ∈ L := by
  induction L with
  | nil => simp [row] at b
  | cons d t ih =>
    rw [row,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
      Nat.testBit_two_pow,decide_eq_true_eq] at b
    rcases b with e | e
    · have eq := congrArg (· / s) e
      have u : 0 < s := by omega
      simp only [Nat.mul_add_div u,Nat.div_eq_of_lt x,Nat.div_eq_of_lt y,Nat.add_zero] at eq
      subst d
      exact ⟨by omega,List.mem_cons_self⟩
    · exact ⟨(ih e).1,List.mem_cons_of_mem _ (ih e).2⟩

private theorem rows_bit {H} (x : a+H.length ≤ s) (y : j < s)
    (b : (rows s a H).testBit (s*c+j)) :
    a ≤ j ∧ ∃ h ∈ H, H[j-a]? = some h ∧ c ∈ h.2 := by
  induction H generalizing a with
  | nil => simp [rows] at b
  | cons h t ih =>
    rw [List.length_cons] at x
    rw [rows,Nat.testBit_or,Bool.or_eq_true] at b
    rcases b with r | r
    · obtain ⟨eq,u⟩ := row_bit (by omega) y r
      subst a
      exact ⟨Nat.le_refl _,h,List.mem_cons_self,by simp,u⟩
    · obtain ⟨lo,p,q,e,u⟩ := ih (by omega) r
      refine ⟨by omega,p,List.mem_cons_of_mem _ q,?_,u⟩
      rw [show j-a = j-(a+1)+1 by omega,List.getElem?_cons_succ,e]

private theorem safe_or {P d} (h : safe P c) : safe P (c ||| d) := by
  let f (z : Nat) := z &&& (c ||| d) == 0
  let g (z : Nat) := z &&& c == 0
  have eq : P.filter f = (P.filter g).filter f := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro z _
    apply Bool.eq_iff_iff.mpr
    simp [f,g,Nat.and_or_distrib_left,Nat.or_eq_zero_iff]
    exact fun h _ => h
  apply decide_eq_true
  change (P.filter f).length ≤ 1
  rw [eq]
  exact Nat.le_trans (List.length_filter_le _ _) (of_decide_eq_true h)

private def Sound (N db : Nat) (W : List (List Nat × Nat)) :=
  ∀ c < 2^(2*N), ∀ j < W.length, db.testBit (W.length*c+j) →
    let z := W[j]?.getD ([],0)
    safe z.1 c ∧ rank z.2 c ≤ 1

private theorem grow_ok {W i} (v : ∀ z ∈ W, Admissible N z.2)
    (u : i < 2*N) (t : Sound N db W) : Sound N (grow W.length (2*N) db i) W := by
  intro c b j r hit
  rw [grow,Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with e | e
  · exact t c b j r e
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at e
  have ge : 2^i ≤ c := by
    apply Nat.le_of_not_gt
    intro lt
    have := Nat.mul_le_mul_left W.length (show c+1 ≤ 2^i from lt)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  let d := c-2^i
  have le : W.length*2^i ≤ W.length*c := Nat.mul_le_mul_left _ ge
  have sub : W.length*c+j-W.length*2^i = W.length*d+j := by unfold d; rw [Nat.mul_sub]; omega
  have lt : d < 2^(2*N) := Nat.lt_of_le_of_lt (Nat.sub_le c _) b
  have q := e.2
  rw [sub,Nat.testBit_and,Bool.and_eq_true,absent_bit lt u r,Bool.not_eq_true'] at q
  have eq : d ||| 2^i = c := (set_digit q.2).trans (Nat.sub_add_cancel ge)
  obtain ⟨p,h⟩ := t d lt j r q.1
  let z := W[j]?.getD ([],0)
  have m : z ∈ W := by simp [z,List.getElem?_eq_getElem r]
  rw [← eq]
  refine ⟨safe_or p,Nat.le_trans ?_ h⟩
  have a := v z m d (List.mem_range.mpr lt) (i/2) (List.mem_range.mpr (by omega))
  by_cases k : i = 2*(i/2)
  · simpa only [← k] using a.1
  · simpa only [show 2*(i/2)+1 = i by omega] using a.2.1

theorem verify_ok {H} (ok : verify N k H) : Trusted N (database N H) (samples N H) k := by
  constructor
  · intro z m
    obtain ⟨h,u,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,_⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok h u)
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨l,d,f⟩ := of_decide_eq_true p
    exact ⟨l,d,f,check_ok q⟩
  · have fromRows : Sound N (rows H.length 0 H) (samples N H) := by
      intro c _ j y b
      simp only [samples,List.length_map] at y b
      obtain ⟨_,h,m,e,u⟩ := rows_bit (Nat.le_of_eq (Nat.zero_add H.length)) y b
      rw [Nat.sub_zero] at e
      have a := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok h m)).2
      have g := List.all_eq_true.mp a c u
      simpa only [samples,List.getElem?_map,e,Option.map_some,Option.getD_some,
        Bool.and_eq_true,decide_eq_true_eq] using g
    have all : Sound N (database N H) (samples N H) := by
      have aux (L : List Nat) (sub : ∀ i ∈ L, i < 2*N) (db) (h : Sound N db (samples N H)) :
          Sound N (L.foldl (grow H.length (2*N)) db) (samples N H) := by
        induction L generalizing db with
        | nil => exact h
        | cons i t ih =>
          apply ih (fun j m => sub j (List.mem_cons_of_mem _ m))
          have a : ∀ z ∈ samples N H, Admissible N z.2 := by
            intro z m
            obtain ⟨q,u,rfl⟩ := List.mem_map.mp m
            exact check_ok (Bool.and_eq_true_iff.mp
              (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok q u)).1).2
          have step := grow_ok a (sub _ List.mem_cons_self) h
          rw [show (samples N H).length = H.length from List.length_map _] at step
          exact step
      exact aux _ (fun _ m => List.mem_range.mp m) _ fromRows
    intro c b j y hit
    have lt := List.mem_range.mp y
    rw [lookup,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight] at hit
    exact all c (List.mem_range.mp b) j lt (Bool.and_eq_true_iff.mp hit).2

end Beavers.Certificate.Packed
