import Beavers.CoverBasis
import Beavers.CoverCases

/-! A binary 00***, a companion 01*** with additional fixed
coordinates and another companion 10*** leave three coordinates
which can still be permuted and complemented. Check the twenty
representatives by normalizing the two extra patterns. -/
namespace Beavers.Small.Cover

structure Change where
  ix : Nat → Nat
  neg : Nat → Bool
  swap : Bool

namespace Change

def Good (r : Change) : Prop :=
  (∀ i ∈ List.range 5, r.ix i < 5 ∧ ∀ j ∈ List.range 5, r.ix i = r.ix j → i = j) ∧
  (∀ i ∈ List.range 5, ∃ j ∈ List.range 5, r.ix j = i)

instance (r) : Decidable (Good r) := by unfold Good; infer_instance

def act (r : Change) (B : Nat → Lit) (i : Nat) :=
  if r.neg i then flip (B (r.ix i)) else B (r.ix i)

def src (r : Change) (j : Nat) :=
  let i := if j < 5 then j else j-5
  if decide (j < 5) == r.neg i then 5+r.ix i else r.ix i

def trans (r : Change) (c : Nat) := bits (fun j => c.testBit (r.src j)) 10

theorem basis {r : Change} (good : r.Good) {B L} (b : Basis B L) : Basis (r.act B) L := by
  have eq (i) : (r.act B i).1 = (B (r.ix i)).1 := by unfold act; split <;> rfl
  constructor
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

theorem apply_code {r : Change} (good : r.Good) (B C) :
    encode (r.act B) C = r.trans (encode B C) := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold trans encode
  rw [bits_at,bits_at]
  by_cases a : j < 10
  · let i := if j < 5 then j else j-5
    have m : i < 5 := by unfold i; split <;> omega
    have t := (good.1 i (List.mem_range.mpr m)).1
    have u : r.src j < 10 := by
      change (if decide (j < 5) == r.neg i then 5+r.ix i else r.ix i) < 10
      split <;> omega
    have e : label (r.act B) j = label B (r.src j) := by
      have n : ¬ 5+r.ix i < 5 := by omega
      by_cases q : j < 5
      · simp only [i,q,↓reduceIte] at t n
        cases p : r.neg j <;> simp [label,act,src,q,p,t,n]
      · simp only [i,q,↓reduceIte] at t n
        cases p : r.neg (j-5) <;> simp [label,act,src,q,p,t,n]
    apply Bool.eq_iff_iff.mpr
    simp [bits_at,u,e]
  simp [a]

end Change

private def count (d : Nat) :=
  ((List.range 3).filter fun j => d.testBit j || d.testBit (5+j)).length

private def normal (d e : Nat) : Change :=
  let swap := decide (count d < count e)
  let x := if swap then e else d
  let y := if swap then d else e
  -- In descending coordinate order put equal signs first, then
  -- opposite signs, followed by coordinates used by just one face.
  let key := fun j =>
    if x.testBit j || x.testBit (5+j) then
      if y.testBit j || y.testBit (5+j) then (if x.testBit j == y.testBit j then 4 else 3)
      else 2
    else if y.testBit j || y.testBit (5+j) then 1 else 0
  let a := if key 0 ≤ key 1 then 0 else 1
  let b := 1-a
  let perm := if key 2 ≤ key a then [2,a,b] else
    if key 2 ≤ key b then [a,2,b] else [a,b,2]
  let ix := fun i => if i < 3 then perm[i]?.getD 0 else if swap then 7-i else i
  ⟨ix,fun i => i < 3 && (x.testBit (ix i) || (!x.testBit (5+ix i) && y.testBit (ix i))),swap⟩

def Left (d : Nat) := Valid d ∧ d.testBit 9 ∧ d.testBit 3 ∧ d ≠ 520
def Right (e : Nat) := Valid e ∧ e.testBit 8 ∧ e.testBit 4 ∧ e ≠ 272
instance (d) : Decidable (Left d) := by unfold Left; infer_instance
instance (e) : Decidable (Right e) := by unfold Right; infer_instance

def Root (r : Change) (d e : Nat) :=
  [r.trans 768, r.trans (if r.swap then e else d), r.trans (if r.swap then d else e)]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
private theorem normalized :
    ∀ d ∈ (List.range 1024).filter (fun x => decide (Left x)),
    ∀ e ∈ (List.range 1024).filter (fun x => decide (Right x)),
    (normal d e).Good ∧ Root (normal d e) d e ∈ roots := by decide +kernel

theorem representative {d e} (a : Left d) (b : Right e) :
    ∃ r : Change, r.Good ∧ Root r d e ∈ roots :=
  ⟨_,normalized d (List.mem_filter.mpr ⟨List.mem_range.mpr a.1.1,decide_eq_true a⟩)
    e (List.mem_filter.mpr ⟨List.mem_range.mpr b.1.1,decide_eq_true b⟩)⟩

theorem roots_info : ∀ R ∈ roots, R.length = 3 ∧ R.Nodup := by decide +kernel

end Beavers.Small.Cover
