import Beavers.CoverChange
import Beavers.EightUpper

/-! Any binary is a starting point for the finite search. In the
saturated input each of its two signs occurs elsewhere together
with the opposite of the other sign. -/
namespace Beavers.Small.Cover
open Classical

theorem Basis.choose {t : Nat} {L : List Nat} (nd : L.Nodup) (dim : L.length = t+2)
    {l k : Lit} (a : l.1 ∈ L) (b : k.1 ∈ L) (ne : k.1 ≠ l.1) :
    ∃ B, Basis (t+2) B L ∧ B (t+1) = l ∧ B t = k := by
  let V := l.1 :: k.1 :: (L.erase l.1).erase k.1
  have km := (List.mem_erase_of_ne ne).mpr b
  have len : V.length = t+2 := by
    simp [V,List.length_erase_of_mem km,List.length_erase_of_mem a,dim]
  have vn : V.Nodup := by
    have d := nd.erase l.1
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨d.not_mem_erase,d.erase _⟩⟩
    exact fun m => (List.mem_cons.mp m).elim (Ne.symm ne)
      (fun p => nd.not_mem_erase (List.mem_of_mem_erase p))
  have mem (i) : i ∈ V ↔ i ∈ L := by
    constructor
    · intro m
      rcases List.mem_cons.mp m with rfl | m
      · exact a
      rcases List.mem_cons.mp m with rfl | m
      · exact b
      exact List.mem_of_mem_erase (List.mem_of_mem_erase m)
    · intro m
      by_cases x : i = l.1
      · exact List.mem_cons.mpr (Or.inl x)
      by_cases y : i = k.1
      · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl y)))
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        ((List.mem_erase_of_ne y).mpr ((List.mem_erase_of_ne x).mpr m)))
  let B (i : Nat) : Lit :=
    if i = (t+1) then l else if i = t then k else (V[(t+1)-i]?.getD 0,true)
  have hi (i : Nat) : (t+1)-i < V.length := by omega
  have read (i) (_p : i < t+2) : (B i).1 = V[(t+1)-i]'(hi i) := by
    by_cases x : i = (t+1)
    · subst i; simp [V,B]
    by_cases y : i = t
    · subst i; simp [V,B]
    simp [B,x,y,List.getElem?_eq_getElem (show (t+1)-i < V.length by omega)]
  refine ⟨B,?_,by simp [B],by simp [B]⟩
  constructor
  · omega
  · intro i p
    rw [read i p]
    exact (mem _).mp (List.getElem_mem _)
  · intro i p j q e
    rw [read i p,read j q] at e
    have := vn.getElem_inj.mp e
    omega
  · intro m p
    obtain ⟨j,u,e⟩ := List.getElem_of_mem ((mem _).mpr p)
    refine ⟨(t+1)-j,by omega,?_⟩
    rw [read _ (by omega)]
    exact (vn.getElem_inj.mpr (by omega)).trans e

theorem Basis.label_inj {n B L} (b : Basis n B L) {i j} (x : i < (n+n)) (y : j < (n+n))
    (e : label n B i = label n B j) : i = j := by
  have ne (l : Lit) : flip l ≠ l := by
    obtain ⟨k,p⟩ := l; cases p <;> simp [flip]
  unfold label at e
  split at e <;> split at e
  · exact b.unique i (by omega) j (by omega) (congrArg Prod.fst e : (flip (B i)).1 = _)
  · have eq := b.unique i (by omega) (j-n) (by omega) (congrArg Prod.fst e : (flip (B i)).1 = _)
    rw [eq] at e; exact False.elim (ne _ e)
  · have u := congrArg Prod.fst e
    have eq := b.unique (i-n) (by omega) j (by omega) u
    rw [eq] at e; exact False.elim (ne _ e.symm)
  · have := b.unique (i-n) (by omega) (j-n) (by omega) (congrArg Prod.fst e)
    omega

structure Certificate (t n cost : Nat) (g : Grid) (roots : List (List Nat)) : Prop where
  dim : g.d = t+2
  verified : Verified g cost
  representative : Representatives t roots
  info : ∀ R ∈ roots, R.length = 3 ∧ R.Nodup
  checked : ∀ R ∈ roots, ∃ stream, g.check n R stream

private theorem label_pos (n : Nat) (B : Nat → Lit) (i : Nat) : label n B (n+i) = B i := by
  simp [label,Nat.not_lt_of_ge (Nat.le_add_right n i)]

/-- The selected faces suffice for the upper bound in any input
containing them, in any signed coordinate system. -/
def Handles (d m cost : Nat) (R : List Nat) : Prop :=
  ∀ {F A L B}, Input F A L → Basis d B L → F.length = m →
    R ⊆ F.map (encode d B) → Prove F A cost

namespace Input
variable {F A L B t n cost g roots} (h : Input F A L) (b : Basis (t+2) B L)
include h b

private theorem from_code {D : Clause} (d : D ∈ F) {i j}
    (eq : encode (t+2) B D = 2^i ||| 2^j) :
    Below D (add (label (t+2) B i) (add (label (t+2) B j) A)) := by
  refine h.below b d ?_
  rw [eq]
  refine ⟨fun _ p => Or.inr (Or.inr p),?_⟩
  intro w a
  have r : (t+2)+w-(t+2) = w := by omega
  have u : ¬ (t+2)+w < (t+2) := by omega
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (rfl | rfl) <;> simp [label,add,a]
  · rintro (rfl | rfl) <;> simp [label,add,u,r]

private theorem anchored {C : Clause} {l k} (p : C l) (q : C k)
    (sub : Below C (add k (add l A))) (x : B (t+1) = l) (y : B t = k) : encode (t+2) B C = anchor t := by
  have e : label (t+2) B (t+2+(t+1)) = l := by rw [label_pos,x]
  have f : label (t+2) B (t+2+t) = k := by rw [label_pos,y]
  apply Nat.eq_of_testBit_eq
  intro j
  change _ = (2^(t+2+t) ||| 2^(t+2+(t+1)) : Nat).testBit j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow,Bool.or_eq_true,
    decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · intro u
    have a : j < ((t+2)+(t+2)) := by
      by_cases z : j < ((t+2)+(t+2))
      · exact z
      simp [encode,bits_at,z] at u
    have m : (label (t+2) B j).1 ∈ L := by
      unfold label; split
      · exact b.mem _ (by assumption)
      exact b.mem _ (by omega)
    rcases sub _ ((enc a).mp u) with r | r | r
    · exact Or.inl (b.label_inj (by omega) a (f.trans r.symm))
    · exact Or.inr (b.label_inj (by omega) a (e.trans r.symm))
    exact False.elim (h.core.free _ m _ r)
  · rintro (rfl | rfl)
    · exact (enc (by omega)).mpr (by rw [f]; exact q)
    · exact (enc (by omega)).mpr (by rw [e]; exact p)

theorem normalized (reps : Representatives t roots)
    (all : ∀ R ∈ roots, Handles (t+2) (n+4) cost R) (len : F.length = n+4)
    {C D E : Clause} (c : C ∈ F) (d : D ∈ F) (e : E ∈ F)
    (x : encode (t+2) B C = anchor t) (y : Left t (encode (t+2) B D))
    (z : Right t (encode (t+2) B E)) : Prove F A cost := by
  obtain ⟨r,a,m⟩ := reps y z
  have s := Change.basis a b
  apply all _ m h s len
  have mem (X) (p : X ∈ F) :
      r.trans (t+2) (encode (t+2) B X) ∈ F.map (encode (t+2) (r.act B)) := by
    rw [← Change.apply_code a]
    exact List.mem_map_of_mem p
  unfold Root
  rw [← x]
  split <;> simp [List.cons_subset,mem _ c,mem _ d,mem _ e]

omit b in
theorem binary_of_roots {C} (reps : Representatives t roots)
    (all : ∀ R ∈ roots, Handles (t+2) (n+4) cost R) (len : F.length = n+4)
    (room : clauseCost (n+2) + 2 ≤ cost)
    (dim : L.length = t+2) (c : C ∈ F) (w : (vars C L).length ≤ 2) :
    Prove F A cost := by
  have := h.core.width h.no c
  obtain ⟨i,m⟩ := List.exists_mem_of_length_pos (show 0 < (vars C L).length by omega)
  obtain ⟨a,u⟩ := mem_vars.mp m
  obtain ⟨v,p⟩ : ∃ v, C (i,v) := u.elim (fun t => ⟨true,t⟩) (fun t => ⟨false,t⟩)
  let l := (i,v)
  obtain ⟨k,b,ne,q,sub⟩ := h.core.binary_other (l := l) h.no a c p w
  obtain ⟨D,d,x,cd⟩ := h.core.second (h.full l a) C
  obtain ⟨E,e,y,ce⟩ := h.core.second (h.full k b) C
  have r := h.core.companion h.sat b c d cd q sub x
  have s := h.core.companion (k := l) h.sat a c e ce p sub.swap y
  obtain ⟨B,z,j,f⟩ := Basis.choose (t := t) (l := l) h.core.nd dim a b ne
  have pair {l k X} (m : l.1 ∈ L) (x : X ∈ F) (t : Below C (add k (add l A)))
      (z : Below X (add (flip k) (add l A))) : Prove F A cost := by
    have unit : Prove F (add l A) 1 :=
      split (k := 0) (j := 0) (Prove.leaf c t) (Prove.leaf x z) (by decide)
    have := h.full.drop (l := l) m
    exact split unit (clauseCost_ok (m := n+2) (h.core.toProblem.set m) drop_sub (by omega)) (by omega)
  by_cases left : encode (t+2) B D = leftPair t
  · have a' := h.from_code z d (i := t) (j := t+2+(t+1)) left
    rw [label_pos] at a'
    simp [label] at a'
    rw [j,f] at a'
    exact pair (l := l) a d sub a'
  by_cases right : encode (t+2) B E = rightPair t
  · have a' := h.from_code z e (i := t+1) (j := t+2+t) right
    rw [label_pos] at a'
    simp [label] at a'
    rw [j,f] at a'
    exact pair b e sub.swap a'
  apply h.normalized z reps all len c d e (h.anchored z p q sub j f)
  · refine ⟨h.valid z d,(enc (by omega)).mpr ?_,(enc (by omega)).mpr ?_,left⟩
    · rwa [label_pos,j]
    · simpa [label,f] using r
  · refine ⟨h.valid z e,(enc (by omega)).mpr ?_,(enc (by omega)).mpr ?_,right⟩
    · rwa [label_pos,f]
    · simpa [label,j] using s

omit b in
theorem binary {C} (cert : Certificate t n cost g roots) (len : F.length = n+4)
    (room : clauseCost (n+2) + 2 ≤ cost)
    (dim : L.length = t+2) (c : C ∈ F) (w : (vars C L).length ≤ 2) :
    Prove F A cost := by
  apply h.binary_of_roots cert.representative _ len room dim c w
  intro R m G D K B input basis length sub
  obtain ⟨stream,ok⟩ := cert.checked _ m
  have info := cert.info _ m
  have target := input.target basis
  have available := fun j u => input.supplied basis (c := j) u
  rw [← cert.dim] at target available sub
  exact cert.verified.solve target available (by rw [info.1,List.length_map,length]; omega)
    sub info.2 ok

end Input
end Beavers.Small.Cover
