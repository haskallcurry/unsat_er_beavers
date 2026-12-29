import Beavers.CoverBasis

/-! Permutations and sign changes on the axes act on clauses by
permuting the bits of their codes. The two companions may exchange
roles when the two axes of the initial binary are interchanged. -/
namespace Beavers.Small.Cover

structure Change where
  ix : Nat → Nat
  neg : Nat → Bool
  swap : Bool

namespace Change

def Good (r : Change) (n : Nat) : Prop :=
  (∀ i ∈ List.range n, r.ix i < n ∧ ∀ j ∈ List.range n, r.ix i = r.ix j → i = j) ∧
  (∀ i ∈ List.range n, ∃ j ∈ List.range n, r.ix j = i)

instance (r n) : Decidable (Good r n) := by unfold Good; infer_instance

def act (r : Change) (B : Nat → Lit) (i : Nat) :=
  if r.neg i then flip (B (r.ix i)) else B (r.ix i)

def src (r : Change) (n : Nat) (j : Nat) :=
  let i := if j < n then j else j-n
  if decide (j < n) == r.neg i then n+r.ix i else r.ix i

def trans (r : Change) (n : Nat) (c : Nat) := bits (fun j => c.testBit (r.src n j)) (n+n)

theorem basis {n} {r : Change} (good : r.Good n) {B L} (b : Basis n B L) : Basis n (r.act B) L := by
  have eq (i) : (r.act B i).1 = (B (r.ix i)).1 := by unfold act; split <;> rfl
  constructor
  · exact b.pos
  · intro i a
    rw [eq]
    exact b.mem _ (good.1 i (List.mem_range.mpr a)).1
  · intro i a j t e
    rw [eq,eq] at e
    have x := good.1 i (List.mem_range.mpr a)
    have y := good.1 j (List.mem_range.mpr t)
    exact x.2 _ (List.mem_range.mpr t) (b.unique _ x.1 _ y.1 e)
  intro k a
  obtain ⟨i,m,e⟩ := b.all k a
  obtain ⟨j,t,u⟩ := good.2 i (List.mem_range.mpr m)
  exact ⟨j,List.mem_range.mp t,by rw [eq,u,e]⟩

theorem apply_code {n} {r : Change} (good : r.Good n) (B C) :
    encode n (r.act B) C = r.trans n (encode n B C) := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold trans encode
  rw [bits_at,bits_at]
  by_cases a : j < (n+n)
  · let i := if j < n then j else j-n
    have m : i < n := by unfold i; split <;> omega
    have t := (good.1 i (List.mem_range.mpr m)).1
    have u : r.src n j < (n+n) := by
      change (if decide (j < n) == r.neg i then n+r.ix i else r.ix i) < (n+n)
      split <;> omega
    have e : label n (r.act B) j = label n B (r.src n j) := by
      have neg : ¬ n+r.ix i < n := by omega
      by_cases q : j < n
      · simp only [i,q,↓reduceIte] at t neg
        cases p : r.neg j <;> simp [label,act,src,q,p,t,neg]
      · simp only [i,q,↓reduceIte] at t neg
        cases p : r.neg (j-n) <;> simp [label,act,src,q,p,t,neg]
    apply Bool.eq_iff_iff.mpr
    simp [bits_at,u,e]
  simp [a]

end Change


def anchor (d : Nat) := 2^(d+2+d) ||| 2^(d+2+(d+1))
def leftPair (d : Nat) := 2^d ||| 2^(d+2+(d+1))
def rightPair (d : Nat) := 2^(d+1) ||| 2^(d+2+d)

def Left (d c : Nat) := Valid (d+2) c ∧ c.testBit (d+2+(d+1)) ∧ c.testBit d ∧ c ≠ leftPair d
def Right (d c : Nat) := Valid (d+2) c ∧ c.testBit (d+2+d) ∧ c.testBit (d+1) ∧ c ≠ rightPair d
instance (d c) : Decidable (Left d c) := by unfold Left; infer_instance
instance (d c) : Decidable (Right d c) := by unfold Right; infer_instance

def Root (d : Nat) (r : Change) (x y : Nat) :=
  [r.trans (d+2) (anchor d), r.trans (d+2) (if r.swap then y else x),
    r.trans (d+2) (if r.swap then x else y)]

def Representatives (d : Nat) (roots : List (List Nat)) :=
  ∀ {x y}, Left d x → Right d y → ∃ r : Change, r.Good (d+2) ∧ Root d r x y ∈ roots

end Beavers.Small.Cover
