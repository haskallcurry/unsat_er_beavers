import Beavers.ProjectionWords

/-! Each input position must select a symbol. Each partial word
obtained by omitting one position has an indicator. All its symbols
being selected forces the indicator true. Finally, no word may have
all its indicators true. -/
namespace Beavers.Projection
open Classical
noncomputable section

def variables (k q : Nat) := k*q + k*q^(k-1)
def count (k q : Nat) := k + k*q^(k-1) + q^k
def length (k q : Nat) := k*q + k*q^(k-1)*k + q^k*k

abbrev Atom (k q : Nat) := (Fin k × Fin q) ⊕ Key k q

def names (k q : Nat) [NeZero q] : List (Atom k q) :=
  (pairs (List.finRange k) (fun _ => List.finRange q)).map Sum.inl ++
    (keys k q).map Sum.inr

variable {k q : Nat} [NeZero q] {i j : Fin k} {a b : Fin q} {w u : Word k q}

theorem names_size (k q : Nat) [NeZero q] : (names k q).length = variables k q := by
  simp [names,variables,pairs_size _ _ (b := q) (fun _ => List.length_finRange)]

theorem names_nd (k q : Nat) [NeZero q] : (names k q).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
  · exact List.Pairwise.imp (fun ne t => ne (Sum.inl.inj t))
      (pairs_nd (List.nodup_finRange _) (fun _ => List.nodup_finRange _))
  · exact List.Pairwise.imp (fun ne t => ne (Sum.inr.inj t)) (keys_nd _ _)
  simp; grind

local instance (k q) : BEq (Atom k q) := instBEqOfDecidableEq
local instance (k q) : LawfulBEq (Atom k q) where
  rfl := decide_eq_true rfl
  eq_of_beq := fun h => of_decide_eq_true h

def x (i : Fin k) (a : Fin q) := (names k q).idxOf (Sum.inl (i,a))
def y (i : Fin k) (w : Word k q) := (names k q).idxOf (Sum.inr (i,cut i w))

theorem input_mem (i : Fin k) (a : Fin q) : Sum.inl (i,a) ∈ names k q := by
  simp [names,List.mem_finRange]

theorem tag_mem (i : Fin k) (w : Word k q) : Sum.inr (i,cut i w) ∈ names k q := by
  simp [names]

theorem x_lt (i : Fin k) (a : Fin q) : x i a < variables k q := by
  rw [← names_size]; exact List.idxOf_lt_length_iff.mpr (input_mem _ _)

theorem y_lt (i : Fin k) (w : Word k q) : y i w < variables k q := by
  rw [← names_size]; exact List.idxOf_lt_length_iff.mpr (tag_mem _ _)

private theorem name_inj {a b : Atom k q} (h : a ∈ names k q)
    (e : (names k q).idxOf a = (names k q).idxOf b) : a = b := by
  have lt := List.idxOf_lt_length_iff.mpr h
  have u := congrArg (fun i => (names k q)[i]?) e
  have t : (names k q).idxOf b < (names k q).length := by rwa [← e]
  simp only [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem t,List.getElem_idxOf,
    Option.some.injEq] at u
  exact u

@[simp] theorem x_eq : x i a = x j b ↔ i = j ∧ a = b := by
  constructor
  · exact fun h => Prod.mk.inj (Sum.inl.inj (name_inj (input_mem _ _) h))
  rintro ⟨rfl,rfl⟩; rfl

@[simp] theorem y_eq : y i w = y j u ↔ i = j ∧ cut i w = cut j u := by
  constructor
  · exact fun h => Prod.mk.inj (Sum.inr.inj (name_inj (tag_mem _ _) h))
  rintro ⟨rfl,h⟩; simp [y,h]

theorem x_ne_y : x i a ≠ y j (u : Word k q) := fun h =>
  by cases name_inj (input_mem _ _) h

def row (v : Fin k → Fin q → Bool) (t : Fin k → Word k q → Bool) : Assignment :=
  fun i => if h : i < (names k q).length then
      match (names k q)[i] with
      | .inl (j,a) => v j a
      | .inr (j,w) => t j w
    else false

@[simp] theorem row_x (v t) (i : Fin k) (a : Fin q) : row v t (x i a) = v i a := by
  simp [row,x,List.idxOf_lt_length_iff.mpr (input_mem i a),List.getElem_idxOf]

@[simp] theorem row_y (v t) (i : Fin k) (w : Word k q) :
    row v t (y i w) = t i (cut i w) := by
  simp [row,y,List.idxOf_lt_length_iff.mpr (tag_mem i w),List.getElem_idxOf]

def select (q : Nat) [NeZero q] (i : Fin k) : Clause :=
  clause ((List.finRange q).map fun a => (x i a,true))

def trigger (p : Key k q) : Clause :=
  clause ((y p.1 p.2,true) :: (other p.1).map fun j => (x j (p.2 j),false))

def block (w : Word k q) : Clause :=
  clause ((List.finRange k).map fun i => (y i w,false))

def formula (k q : Nat) [NeZero q] : CNF :=
  (List.finRange k).map (select q) ++ (keys k q).map trigger ++ (words k q).map block

@[simp] theorem select_mem (q : Nat) [NeZero q] (i : Fin k) : select q i ∈ formula k q :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i)))

theorem trigger_mem {p : Key k q} (h : p ∈ keys k q) : trigger p ∈ formula k q :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))

@[simp] theorem block_mem (w : Word k q) : block w ∈ formula k q :=
  List.mem_append_right _ (List.mem_map_of_mem (in_words w))

theorem cases_formula {C} (c : C ∈ formula k q) :
    (∃ i : Fin k, C = select q i) ∨ (∃ p ∈ keys k q, C = trigger p) ∨
    ∃ w : Word k q, C = block w := by
  rcases List.mem_append.mp c with r | r
  · rcases List.mem_append.mp r with s | s
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp s; exact .inl ⟨i,rfl⟩
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp s; exact .inr (.inl ⟨p,h,rfl⟩)
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp r
  exact .inr (.inr ⟨w,rfl⟩)

theorem bounded (k q) [NeZero q] : Bounded (formula k q) (variables k q) := by
  rintro i ⟨C,c,b,h⟩
  rcases cases_formula c with ⟨j,rfl⟩ | ⟨⟨j,w⟩,_,rfl⟩ | ⟨w,rfl⟩
  · obtain ⟨a,_,t⟩ := List.mem_map.mp h
    exact (Prod.mk.inj t).1 ▸ x_lt j a
  · rcases List.mem_cons.mp h with t | m
    · exact (Prod.mk.inj t).1.symm ▸ y_lt j w
    obtain ⟨i,_,t⟩ := List.mem_map.mp m
    exact (Prod.mk.inj t).1 ▸ x_lt _ _
  obtain ⟨j,_,t⟩ := List.mem_map.mp h
  exact (Prod.mk.inj t).1 ▸ y_lt _ _

theorem active (i : Nat) (h : i < variables k q) : Uses (formula k q) i := by
  rw [← names_size] at h
  have m := List.getElem_mem h
  have e := (names_nd k q).idxOf_getElem i h
  generalize (names k q)[i] = a at m e
  rcases a with ⟨j,b⟩ | ⟨j,w⟩
  · change x j b = i at e
    subst i
    exact ⟨_,select_mem q j,true,List.mem_map_of_mem (List.mem_finRange b)⟩
  have zero : w j = 0 := by simpa [names] using m
  have eq : y j w = i := by rw [y,(cut_id _ _).mpr zero]; exact e
  rw [← eq]
  exact ⟨_,block_mem w,false,List.mem_map_of_mem (List.mem_finRange j)⟩

theorem formula_size (k q) [NeZero q] : (formula k q).length = count k q := by
  simp [formula,count,Nat.add_assoc]

theorem literal_count (k q) [NeZero q] (hk : 1 ≤ k) :
    literalCount (variables k q) (formula k q) = length k q := by
  have bound {D} (d : D ∈ formula k q) (l : Lit) (m : D l) : l.1 < variables k q :=
    bounded _ _ _ ⟨_,d,l.2,m⟩
  have xnd {I : List (Fin k)} (nd : I.Nodup) (f : Fin k → Fin q) :
      (I.map fun i => (x i (f i),false)).Nodup :=
    List.pairwise_map.mpr (nd.imp fun ne e => ne (x_eq.mp (Prod.mk.inj e).1).1)
  have sw (i : Fin k) (_ : i ∈ List.finRange k) :
      literalWidth (variables k q) (select q i) = q := by
    refine Eq.trans (literalWidth_eq (L := (List.finRange q).map fun a => (x i a,true))
      (List.pairwise_map.mpr ?_) (bound (select_mem q i)) (fun _ => Iff.rfl)) ?_
    · exact (List.nodup_finRange _).imp fun ne e => ne (x_eq.mp (Prod.mk.inj e).1).2
    simp
  have tw (p : Key k q) (m : p ∈ keys k q) :
      literalWidth (variables k q) (trigger p) = k := by
    refine Eq.trans (literalWidth_eq (L := (y p.1 p.2,true) ::
      (other p.1).map fun j => (x j (p.2 j),false))
      (List.nodup_cons.mpr ⟨by simp,xnd (other_nd _) _⟩)
      (bound (trigger_mem m)) (fun _ => Iff.rfl)) ?_
    simp; omega
  have bw (w : Word k q) (_ : w ∈ words k q) :
      literalWidth (variables k q) (block w) = k := by
    refine Eq.trans (literalWidth_eq (L := (List.finRange k).map fun i => (y i w,false))
      (List.pairwise_map.mpr ?_) (bound (block_mem w)) (fun _ => Iff.rfl)) ?_
    · exact (List.nodup_finRange _).imp fun ne e => ne (y_eq.mp (Prod.mk.inj e).1).1
    simp
  rw [formula,literalCount_append,literalCount_append,literalCount_map sw,
    literalCount_map tw,literalCount_map bw,List.length_finRange,keys_size,words_size]
  rfl

end
end Beavers.Projection
