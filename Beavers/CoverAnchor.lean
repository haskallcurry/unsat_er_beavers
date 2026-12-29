import Beavers.CoverSymmetry

/-! Any binary is a starting point for the finite search. In the
saturated input each of its two signs occurs elsewhere together
with the opposite of the other sign. -/
namespace Beavers.Small.Cover
open Classical

theorem Basis.choose {L : List Nat} (nd : L.Nodup) (dim : L.length = 5)
    {l k : Lit} (a : l.1 ∈ L) (b : k.1 ∈ L) (ne : k.1 ≠ l.1) :
    ∃ B, Basis B L ∧ B 4 = l ∧ B 3 = k := by
  let V := l.1 :: k.1 :: (L.erase l.1).erase k.1
  have t := (List.mem_erase_of_ne ne).mpr b
  have len : V.length = 5 := by
    simp [V,List.length_erase_of_mem t,List.length_erase_of_mem a,dim]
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
    if i = 4 then l else if i = 3 then k else (V[4-i]?.getD 0,true)
  have hi (i : Nat) : 4-i < V.length := by omega
  have read (i) (_p : i < 5) : (B i).1 = V[4-i]'(hi i) := by
    by_cases x : i = 4
    · subst i; rfl
    by_cases y : i = 3
    · subst i; rfl
    simp [B,x,y,List.getElem?_eq_getElem (show 4-i < V.length by omega)]
  refine ⟨B,?_,rfl,rfl⟩
  constructor
  · intro i p
    rw [read i p]
    exact (mem _).mp (List.getElem_mem _)
  · intro i p j q e
    rw [read i p,read j q] at e
    have := vn.getElem_inj.mp e
    omega
  · intro m p
    obtain ⟨j,u,e⟩ := List.getElem_of_mem ((mem _).mpr p)
    refine ⟨4-j,by omega,?_⟩
    rw [read _ (by omega)]
    exact (vn.getElem_inj.mpr (by omega)).trans e

theorem Basis.label_inj {B L} (b : Basis B L) {i j} (x : i < 10) (y : j < 10)
    (e : label B i = label B j) : i = j := by
  have ne (l : Lit) : flip l ≠ l := by
    obtain ⟨k,p⟩ := l; cases p <;> simp [flip]
  unfold label at e
  split at e <;> split at e
  · exact b.unique i (by omega) j (by omega) (congrArg Prod.fst e : (flip (B i)).1 = _)
  · have eq := b.unique i (by omega) (j-5) (by omega) (congrArg Prod.fst e : (flip (B i)).1 = _)
    rw [eq] at e; exact False.elim (ne _ e)
  · have u := congrArg Prod.fst e
    have eq := b.unique (i-5) (by omega) j (by omega) u
    rw [eq] at e; exact False.elim (ne _ e.symm)
  · have := b.unique (i-5) (by omega) (j-5) (by omega) (congrArg Prod.fst e)
    omega

namespace Input
variable {F A L B} (h : Input F A L) (b : Basis B L)
include h b

private theorem from_code {D : Clause} (d : D ∈ F) {i j}
    (eq : encode B D = 2^i ||| 2^j) :
    Below D (add (label B i) (add (label B j) A)) := by
  refine h.below b d ?_
  rw [eq]
  refine ⟨fun _ p => Or.inr (Or.inr p),?_⟩
  intro t a
  have r : 5+t-5 = t := by omega
  have u : ¬ 5+t < 5 := by omega
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (rfl | rfl) <;> simp [label,add,a]
  · rintro (rfl | rfl) <;> simp [label,add,u,r]

private theorem anchored {C : Clause} {l k} (p : C l) (q : C k)
    (t : Below C (add k (add l A))) (x : B 4 = l) (y : B 3 = k) : encode B C = 768 := by
  have e : label B 9 = l := x
  have f : label B 8 = k := y
  apply Nat.eq_of_testBit_eq
  intro j
  change _ = (2^8 ||| 2^9 : Nat).testBit j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow,Bool.or_eq_true,
    decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · intro u
    have a : j < 10 := by
      by_cases z : j < 10
      · exact z
      simp [encode,bits_at,z] at u
    have m : (label B j).1 ∈ L := by
      unfold label; split
      · exact b.mem _ (by assumption)
      exact b.mem _ (by omega)
    rcases t _ ((enc a).mp u) with r | r | r
    · exact Or.inl (b.label_inj (by decide) a (f.trans r.symm))
    · exact Or.inr (b.label_inj (by decide) a (e.trans r.symm))
    exact False.elim (h.core.free _ m _ r)
  · rintro (rfl | rfl)
    · exact (enc (by decide)).mpr (by rw [f]; exact q)
    · exact (enc (by decide)).mpr (by rw [e]; exact p)

theorem normalized {C D E : Clause}
    (c : C ∈ F) (d : D ∈ F) (e : E ∈ F)
    (x : encode B C = 768) (y : Left (encode B D)) (z : Right (encode B E)) :
    Prove F A 10 := by
  obtain ⟨r,g,m⟩ := representative y z
  have s := Change.basis g b
  obtain ⟨stream,ok⟩ := checked _ m
  have info := roots_info _ m
  apply (h.target s).solve (fun _ => h.supplied s) info.1 _ info.2 ok
  have mem (X) (a : X ∈ F) : r.trans (encode B X) ∈ F.map (encode (r.act B)) := by
    rw [← Change.apply_code g]
    exact List.mem_map_of_mem a
  unfold Root
  rw [← x]
  split <;> simp [List.cons_subset,mem _ c,mem _ d,mem _ e]

omit b in
theorem binary {C} (dim : L.length = 5) (c : C ∈ F) (w : (vars C L).length ≤ 2) :
    Prove F A 10 := by
  have := h.core.width h.no c
  obtain ⟨i,m⟩ := List.exists_mem_of_length_pos (show 0 < (vars C L).length by omega)
  obtain ⟨a,u⟩ := mem_vars.mp m
  obtain ⟨v,p⟩ : ∃ v, C (i,v) := u.elim (fun t => ⟨true,t⟩) (fun t => ⟨false,t⟩)
  let l := (i,v)
  obtain ⟨k,b,ne,q,t⟩ := h.core.binary_other (l := l) h.no a c p w
  obtain ⟨D,d,x,cd⟩ := h.core.second (h.full l a) C
  obtain ⟨E,e,y,ce⟩ := h.core.second (h.full k b) C
  have r := h.core.companion h.sat b c d cd q t x
  have s := h.core.companion (k := l) h.sat a c e ce p t.swap y
  obtain ⟨B,z,j,f⟩ := Basis.choose (l := l) h.core.nd dim a b ne
  have pair {l k X} (m : l.1 ∈ L) (x : X ∈ F) (t : Below C (add k (add l A)))
      (z : Below X (add (flip k) (add l A))) : Prove F A 10 := by
    have unit : Prove F (add l A) 1 :=
      split (k := 0) (j := 0) (Prove.leaf c t) (Prove.leaf x z) (by decide)
    have := h.full.drop (l := l) m
    have := h.len
    exact split unit (by_clauses 6 (h.core.toProblem.set m).toState drop_sub (by omega)) (by decide)
  by_cases left : encode B D = 520
  · have a' := h.from_code z d (i := 3) (j := 9) left
    change Below D (add (flip (B 3)) (add (B 4) A)) at a'
    rw [j,f] at a'
    exact pair (l := l) a d t a'
  by_cases right : encode B E = 272
  · have a' := h.from_code z e (i := 4) (j := 8) right
    change Below E (add (flip (B 4)) (add (B 3) A)) at a'
    rw [j,f] at a'
    exact pair b e t.swap a'
  apply h.normalized z c d e (h.anchored z p q t j f)
  · refine ⟨h.valid z d,(enc (by decide)).mpr ?_,(enc (by decide)).mpr ?_,left⟩
    · change D (B 4); rwa [j]
    · change D (flip (B 3)); rwa [f]
  · refine ⟨h.valid z e,(enc (by decide)).mpr ?_,(enc (by decide)).mpr ?_,right⟩
    · change E (B 3); rwa [f]
    · change E (flip (B 4)); rwa [j]

end Input
end Beavers.Small.Cover
