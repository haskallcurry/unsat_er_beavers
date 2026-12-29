import Beavers.CoverSound
import Beavers.Structure

/-! Encode active literals as signed coordinates. A choice of basis
can permute the variables and exchange the two signs independently. -/
namespace Beavers.Small.Cover
open Classical

def bits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => bits f n ||| if f n then 2^n else 0

theorem bits_bound (f n) : bits f n < 2^n := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    rw [bits]
    have t : 2^n < 2^(n+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    apply Nat.or_lt_two_pow (Nat.lt_trans ih t)
    split <;> omega

theorem bits_at (f n i) : (bits f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    rw [bits,Nat.testBit_or,ih]
    by_cases h : i = n
    · subst i
      cases f n <;> simp
    · have eq : i < n+1 ↔ i < n := by omega
      cases f n <;> simp [eq,Ne.symm h]

def label (n : Nat) (B : Nat → Lit) (j : Nat) := if j < n then flip (B j) else B (j-n)

noncomputable def encode (n : Nat) (B : Nat → Lit) (C : Clause) :=
  bits (fun j => decide (C (label n B j))) (n+n)

theorem enc {n B C j} (a : j < (n+n)) : (encode n B C).testBit j ↔ C (label n B j) := by
  simp [encode,bits_at,a]

theorem low_bit {n B C j} (a : j < n) : (encode n B C).testBit j ↔ C (flip (B j)) := by
  rw [enc (by omega)]; simp [label,a]

theorem high_bit {n B C j} (a : j < n) : (encode n B C).testBit (n+j) ↔ C (B j) := by
  rw [enc (by omega)]; simp [label,Nat.not_lt_of_ge (show n ≤ n+j by omega)]

structure Basis (n : Nat) (B : Nat → Lit) (L : List Nat) : Prop where
  pos : 0 < n
  mem : ∀ i < n, (B i).1 ∈ L
  unique : ∀ i < n, ∀ j < n, (B i).1 = (B j).1 → i = j
  all : ∀ k ∈ L, ∃ i < n, (B i).1 = k

structure Input (F A L) : Prop where
  core : Core F A L
  sat : Saturated F A L
  full : Full F L
  no : ¬ HasUnit F A

theorem Basis.names {n B L} (b : Basis n B L) {l} (m : l.1 ∈ L) :
    ∃ j < n, l = flip (B j) ∨ l = B j := by
  obtain ⟨j,a,e⟩ := b.all _ m
  exact ⟨j,a,byContradiction fun n => ne_of_flip
    (fun t => n (Or.inr t)) (fun t => n (Or.inl t)) e.symm⟩

/-- Setting a literal missing from C to true leaves C essential in
the restriction. Thus it can be true on a private vertex of C. -/
theorem witness {F A L l C} (s : Core F A L) (sat : Saturated F A L)
    (a : l.1 ∈ L) (c : C ∈ F) (miss : ¬ C l) :
    ∃ v, ¬ Sat v A ∧ v l.1 = l.2 ∧ ¬ Sat v C ∧ ∀ D ∈ F, D ≠ C → Sat v D := by
  let G := dropLit F l
  let H := add (flip l) A
  have g : C ∈ G := in_drop.mpr ⟨c,miss⟩
  have p := s.toProblem.set a
  obtain ⟨v,q,m⟩ : ∃ v, ¬ Sat v H ∧ Models v (G.erase C) := by
    apply byContradiction
    intro no
    have z : State (G.erase C) H := ⟨p.valid,fun v q m => no ⟨v,q,m⟩⟩
    have le : G.length ≤ (G.erase C).length := sat l a _ List.erase_subset z
    have := List.length_pos_of_mem g
    rw [List.length_erase_of_mem g] at le; omega
  have t : v l.1 = l.2 := by
    have e : v l.1 ≠ !l.2 := fun n => q ⟨flip l,Or.inl rfl,n⟩
    cases e1 : v l.1 <;> cases e2 : l.2 <;> simp [e1,e2] at e ⊢
  have neg : ¬ Sat v A := fun ⟨j,b,u⟩ => q ⟨_,Or.inr b,u⟩
  have good (D) (d : D ∈ F) (ne : D ≠ C) : Sat v D := by
    by_cases r : D l
    · exact ⟨l,r,t⟩
    exact m D ((List.mem_erase_of_ne ne).mpr (in_drop.mpr ⟨d,r⟩))
  refine ⟨v,neg,t,fun x => s.cover v neg ?_,good⟩
  intro D d
  by_cases r : D = C
  · exact r.symm ▸ x
  exact good D d r

namespace Input
variable {n F A L B} (h : Input F A L) (b : Basis n B L)
include h b

theorem below {C R} (c : C ∈ F) (t : Extends n B A R (encode n B C)) : Below C R := by
  intro l p
  rcases h.core.scope C c l p with x | m
  · exact t.1 _ x
  obtain ⟨i,a,rfl | rfl⟩ := b.names m
  · exact (t.2 _ a).1 ((low_bit a).mpr p)
  · exact (t.2 _ a).2 ((high_bit a).mpr p)

theorem supplied {c} (m : c ∈ F.map (encode n B)) : Supplied n B F A c := by
  obtain ⟨C,c,rfl⟩ := List.mem_map.mp m
  exact ⟨_,c,fun _ => h.below b c⟩

theorem unique {C D} (c : C ∈ F) (d : D ∈ F) (e : encode n B C = encode n B D) : C = D := by
  apply h.core.irredundant c d
  refine h.below b (R := fun x => A x ∨ D x) c ?_
  rw [e]
  exact ⟨fun _ p => Or.inl p,fun _ a =>
    ⟨fun x => Or.inr ((low_bit a).mp x),fun x => Or.inr ((high_bit a).mp x)⟩⟩

theorem valid {C} (c : C ∈ F) : Valid n (encode n B C) := by
  have lone (i : Nat) (lt : i < (n+n))
      (one : ∀ j < (n+n), (encode n B C).testBit j → j = i) : False := by
    apply h.no
    refine ⟨C,c,h.core.live C c,label n B i,h.below b c ⟨fun _ p => Or.inr p,?_⟩⟩
    intro j a
    constructor
    · intro p
      have e := one _ (by omega) p
      exact Or.inl (by rw [← e]; simp [label,a])
    · intro p
      have e := one _ (by omega) p
      exact Or.inl (by rw [← e]; simp [label,Nat.not_lt_of_ge (show n ≤ n+j by omega)])
  have bad (i) (lt : i < (n+n)) : encode n B C ≠ 2^i := by
    intro eq
    exact lone i lt fun j _ t => by rw [eq,Nat.testBit_two_pow] at t; exact (of_decide_eq_true t).symm
  refine ⟨bits_bound _ _,fun eq => lone 0 (by have := b.pos; omega) (fun j _ t => by simp [eq] at t),?_⟩
  intro j m
  have a := List.mem_range.mp m
  refine ⟨fun p => Bool.eq_false_iff.mpr (fun q =>
    (h.core.live C c).opposite ((high_bit a).mp q) ((low_bit a).mp p)),bad j (by omega),
    bad _ (by omega)⟩

theorem hits {v : Nat} {w : Assignment} (q : ¬ Sat w A)
    (coordinates : ∀ j < n, (v.testBit j ↔ w (B j).1 = (B j).2))
    {C} (c : C ∈ F) : Hits n (encode n B C) v ↔ ¬ Sat w C := by
  have neg (j) (m : j < n) : v.testBit j = false ↔ w (B j).1 = !(B j).2 := by
    have t := coordinates _ m
    cases e : v.testBit j <;> cases f : w (B j).1 <;> cases u : (B j).2 <;>
      simp [e,f,u] at t ⊢
  constructor
  · rintro p ⟨l,x,y⟩
    rcases h.core.scope C c l x with a | a
    · exact q ⟨_,a,y⟩
    obtain ⟨j,m,rfl | rfl⟩ := b.names a
    · have r := (p _ (List.mem_range.mpr m)).1 ((low_bit m).mpr x)
      exact Bool.noConfusion (r.symm.trans ((neg j m).mpr y))
    · have r := (p _ (List.mem_range.mpr m)).2 ((high_bit m).mpr x)
      exact Bool.noConfusion (((coordinates j m).mpr y).symm.trans r)
  intro n j a
  have m := List.mem_range.mp a
  refine ⟨fun p => ?_,fun p => Bool.eq_false_iff.mpr (fun t =>
    n ⟨_,(high_bit m).mp p,(coordinates _ m).mp t⟩)⟩
  apply Decidable.byContradiction
  intro no
  exact n ⟨_,(low_bit m).mp p,(neg j m).mp (Bool.eq_false_iff.mpr no)⟩

theorem covers (v : Nat) : ∃ c ∈ F.map (encode n B), Hits n c v := by
  obtain ⟨u,neg⟩ := h.core.valid
  let w : Assignment := fun j =>
    if p : ∃ i < n, (B i).1 = j then
      if v.testBit (choose p) then (B (choose p)).2 else !(B (choose p)).2
    else u j
  have q : ¬ Sat w A := by
    rintro ⟨⟨j,r⟩,x,y⟩
    change w j = r at y
    unfold w at y
    split at y
    · rename_i p
      obtain ⟨i,a,rfl⟩ := p
      exact h.core.free _ (b.mem i a) _ x
    · exact neg ⟨_,x,y⟩
  have coords (i) (a : i < n) : v.testBit i ↔ w (B i).1 = (B i).2 := by
    have p : ∃ j < n, (B j).1 = (B i).1 := ⟨i,a,rfl⟩
    have eq := b.unique _ (choose_spec p).1 i a (choose_spec p).2
    simp [w,p,eq]
  apply byContradiction
  intro no
  exact h.core.cover w q fun C c => byContradiction (fun bad =>
    no ⟨_,List.mem_map_of_mem c,(h.hits b q coords c).mpr bad⟩)

private theorem realized {C w} (c : C ∈ F) (q : ¬ Sat w A) (bad : ¬ Sat w C)
    (ok : ∀ D ∈ F, D ≠ C → Sat w D) :
    ∃ v < 2^n, Private n (F.map (encode n B)) (encode n B C) v ∧
      ∀ j < n, (v.testBit j ↔ w (B j).1 = (B j).2) := by
  let v := bits (fun i => decide (w (B i).1 = (B i).2)) n
  have coords (j) (m : j < n) : v.testBit j ↔ w (B j).1 = (B j).2 := by
    simp [v,bits_at,m]
  refine ⟨v,bits_bound _ _,⟨(h.hits b q coords c).mpr bad,?_⟩,coords⟩
  intro d m ne x
  obtain ⟨D,d,rfl⟩ := List.mem_map.mp m
  exact (h.hits b q coords d).mp x (ok _ d (by rintro rfl; contradiction))

theorem target : Target n (F.map (encode n B)) := by
  refine ⟨?_,?_,fun v _ => h.covers b v,?_,?_⟩
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun c d n x => n (h.unique b c d x)) h.core.nodup
  · rintro _ m
    obtain ⟨C,c,rfl⟩ := List.mem_map.mp m
    exact h.valid b c
  · intro x m j a
    obtain ⟨C,c,rfl⟩ := List.mem_map.mp m
    have lt := List.mem_range.mp a
    constructor
    · intro z
      have miss : ¬ C (flip (B j)) := fun p => Bool.noConfusion (z.symm.trans ((low_bit lt).mpr p))
      obtain ⟨w,q,t,u,y⟩ := witness (l := flip (B j)) h.core h.sat (b.mem j lt) c miss
      obtain ⟨v,r,p,f⟩ := h.realized b c q u y
      refine ⟨v,r,p,Bool.eq_false_iff.mpr (fun x => ?_)⟩
      change w (B j).1 = !(B j).2 at t
      have eq := (f _ lt).mp x
      rw [eq] at t
      cases e : (B j).2 <;> simp [e] at t
    · intro z
      have miss : ¬ C (B j) := fun p => Bool.noConfusion (z.symm.trans ((high_bit lt).mpr p))
      obtain ⟨w,q,t,u,y⟩ := witness h.core h.sat (b.mem j lt) c miss
      obtain ⟨v,r,p,f⟩ := h.realized b c q u y
      exact ⟨v,r,p,(f _ lt).mpr t⟩
  · intro j a
    have r : (label n B j).1 ∈ L := by
      unfold label; split
      · exact b.mem _ (by assumption)
      exact b.mem _ (by omega)
    obtain ⟨C,c,p⟩ := h.core.occurs (l := label n B j) r
    obtain ⟨D,d,t,ne⟩ := h.core.second (h.full _ r) C
    exact ⟨_,List.mem_map_of_mem c,_,List.mem_map_of_mem d,
      fun e => ne (h.unique b c d e),(enc a).mpr p,(enc a).mpr t⟩

end Input
end Beavers.Small.Cover
