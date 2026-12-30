import Beavers.LiteralBounds

/-! A q-ary word of length k has k projections obtained by deleting
one position. If two words agree on two different projections, they
are the same word. Store a projection with zero in the deleted position. -/
namespace Beavers.Projection
open Classical

abbrev Word (k q : Nat) := Fin k → Fin q
abbrev Key (k q : Nat) := Fin k × Word k q

variable {k q : Nat} [NeZero q]

def put (i : Fin k) (v : Fin q) (w : Word k q) : Word k q :=
  fun j => if j = i then v else w j

def cut (i : Fin k) (w : Word k q) := put i 0 w

@[simp] theorem cut_self (i : Fin k) (w : Word k q) : cut i w i = 0 := by simp [cut,put]

@[simp] theorem cut_id (i : Fin k) (w : Word k q) : cut i w = w ↔ w i = 0 := by
  constructor
  · intro p; rw [← p]; exact cut_self i w
  intro p
  funext j
  by_cases a : j = i <;> simp [cut,put,a,p]

theorem cut_iff {i : Fin k} {a b : Word k q} :
    cut i a = cut i b ↔ ∀ j, j ≠ i → a j = b j := by
  constructor
  · intro p j ne; simpa [cut,put,ne] using congrFun p j
  intro p
  funext j
  by_cases ne : j = i
  · simp [ne]
  simp [cut,put,ne,p _ ne]

theorem disagree {i j : Fin k} {a b : Word k q} (p : a j ≠ b j) (ne : i ≠ j) :
    cut i a ≠ cut i b := fun h => p (cut_iff.mp h j (Ne.symm ne))

omit [NeZero q] in
theorem different {a b : Word k q} (h : a ≠ b) : ∃ j, a j ≠ b j :=
  byContradiction fun no => h (funext fun j => byContradiction fun t => no ⟨j,t⟩)

theorem second (hk : 2 ≤ k) (i : Fin k) : ∃ j : Fin k, j ≠ i := by
  by_cases h : i.val = 0
  · exact ⟨⟨1,by omega⟩,fun e => by have := congrArg Fin.val e; simp at this; omega⟩
  exact ⟨⟨0,by omega⟩,fun e => h (congrArg Fin.val e.symm)⟩

private theorem flat_length {α β} {L : List α} {f : α → List β} {b : Nat}
    (h : ∀ i ∈ L, (f i).length = b) : (L.flatMap f).length = L.length * b := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,
      h i List.mem_cons_self,ih (fun _ m => h _ (List.mem_cons_of_mem _ m)),Nat.add_comm]

/-- Enumerate words that vanish away from a given set of positions. -/
def enumerate (q : Nat) [NeZero q] : List (Fin k) → List (Word k q)
  | [] => [fun _ => 0]
  | i :: L => (List.finRange q).flatMap fun v => (enumerate q L).map (put i v)

theorem enum_size (L : List (Fin k)) : (enumerate q L).length = q^L.length := by
  induction L with
  | nil => simp [enumerate]
  | cons i L ih =>
    rw [enumerate,flat_length (b := q^L.length) (by simp [ih]),
      List.length_finRange,List.length_cons,Nat.pow_succ,Nat.mul_comm]

theorem mem_enum {L : List (Fin k)} {w : Word k q} :
    w ∈ enumerate q L ↔ ∀ j, j ∉ L → w j = 0 := by
  induction L generalizing w with
  | nil => simp [enumerate,funext_iff]
  | cons i L ih =>
    simp only [enumerate,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨v,_,u,h,rfl⟩ j n
      have ⟨ne,b⟩ := not_or.mp (mt List.mem_cons.mpr n)
      simp [put,ne,ih.mp h _ b]
    intro h
    refine ⟨w i,List.mem_finRange _,cut i w,ih.mpr ?_,?_⟩
    · intro j n
      by_cases a : j = i
      · simp [a]
      simp [cut,put,a,h j (by simp [a,n])]
    funext j; by_cases a : j = i <;> simp [put,cut,a]

theorem enum_nd {L : List (Fin k)} (h : L.Nodup) : (enumerate q L).Nodup := by
  induction L with
  | nil => simp [enumerate]
  | cons i L ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    rw [enumerate]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro v _
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ (ih nd)
      intro a b x y d eq
      apply d
      funext j
      by_cases t : j = i
      · rw [t,mem_enum.mp x i ne,mem_enum.mp y i ne]
      simpa [put,t] using congrFun eq j
    apply List.Pairwise.imp_of_mem _ (List.nodup_finRange _)
    intro a b _ _ ne u r v s eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp r
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp s
    exact ne (by simpa [put] using congrFun eq i)

def words (k q : Nat) [NeZero q] := enumerate q (List.finRange k)

@[simp] theorem in_words (w : Word k q) : w ∈ words k q :=
  mem_enum.mpr fun _ h => False.elim (h (List.mem_finRange _))

theorem words_nd (k q : Nat) [NeZero q] : (words k q).Nodup :=
  enum_nd (List.nodup_finRange _)

@[simp] theorem words_size (k q : Nat) [NeZero q] : (words k q).length = q^k := by
  simp [words,enum_size]

def other (i : Fin k) := (List.finRange k).erase i

@[simp] theorem other_iff {i j : Fin k} : j ∈ other i ↔ j ≠ i := by
  constructor
  · intro h eq; subst j; exact (List.nodup_finRange k).not_mem_erase h
  exact fun ne => (List.mem_erase_of_ne ne).mpr (List.mem_finRange _)

theorem other_nd (i : Fin k) : (other i).Nodup := (List.nodup_finRange k).erase i

@[simp] theorem other_size (i : Fin k) : (other i).length = k-1 := by
  rw [other,List.length_erase_of_mem (List.mem_finRange i),List.length_finRange]

def pairs {α β} (L : List α) (f : α → List β) := L.flatMap fun i => (f i).map (Prod.mk i)

@[simp] theorem mem_pairs {α β} {L : List α} {f : α → List β} {i w} :
    (i,w) ∈ pairs L f ↔ i ∈ L ∧ w ∈ f i := by
  simp [pairs]

theorem pairs_size {α β} (L : List α) (f : α → List β) {b}
    (h : ∀ i, (f i).length = b) : (pairs L f).length = L.length * b :=
  flat_length (fun i _ => by simp [h])

theorem pairs_nd {α β} {L : List α} {f : α → List β} (a : L.Nodup) (b : ∀ i, (f i).Nodup) :
    (pairs L f).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    exact List.pairwise_map.mpr (List.Pairwise.imp (fun ne t => ne (Prod.mk.inj t).2) (b i))
  refine List.Pairwise.imp_of_mem ?_ a
  intro i j _ _ ne u r v s eq
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp r
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp s
  exact ne (Prod.mk.inj eq).1

def keys (k q : Nat) [NeZero q] : List (Key k q) :=
  pairs (List.finRange k) fun i => enumerate q (other i)

@[simp] theorem key_iff {i} {w : Word k q} : (i,w) ∈ keys k q ↔ w i = 0 := by
  simp [keys,mem_enum]

theorem keys_nd (k q : Nat) [NeZero q] : (keys k q).Nodup :=
  pairs_nd (List.nodup_finRange k) (fun i => enum_nd (other_nd i))

@[simp] theorem keys_size (k q : Nat) [NeZero q] : (keys k q).length = k*q^(k-1) := by
  rw [keys,pairs_size _ _ (b := q^(k-1)) (by simp [enum_size]),List.length_finRange]

end Beavers.Projection
