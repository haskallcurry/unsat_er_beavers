import Beavers.CoverSound

/-! Queries for the cube searches. A vertex needs one more clause.
A missing literal needs two, and a literal seen only once needs one
more. Pairwise disjoint sets of candidates have additive demands. -/
namespace Beavers.Small.Cover

/-- Reduce an index to a numeral before looking up its row. This lets
the kernel share reductions across different paths to the same row. -/
def lookup {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x+1 with
  | 0 => f 0
  | n+1 => f n

theorem lookup_eq {α : Type} (x : Nat) (f : Nat → α) : lookup x f = f x := rfl

structure Masks where
  dim : Nat
  size : Nat
  slot : Nat → Nat
  code : Nat → Nat
  face : Nat → Nat
  first : Nat → Nat
  hull : Nat → Nat
  through : Nat → Nat
  signs : Nat → Nat

inductive Query
  | clipped (i rest : Nat)
  | single (tag rest : Nat)
  | group (width reserve extra rest : Nat)

namespace Query

def reserve (width : Nat) (row : Nat → Nat × Nat) (s : Nat) : Nat → Option (Nat × Nat)
  | 0 => some (0,0)
  | n+1 => do
    let d := row (s &&& (2^width-1))
    if d.2 == 0 then none else
    let r ← reserve width row (s >>> width) n
    if d.1 &&& r.1 == 0 then some (d.1 ||| r.1,d.2 + r.2) else none

/-- If the reserved slots account for all but one clause, every
demand disjoint from them must be met by that same clause. -/
def common (width : Nat) (row : Nat → Nat × Nat) (exceptMask s : Nat) : Nat → Option Nat
  | 0 =>
    let d := row (s &&& (2^width-1))
    if d.2 == 0 || d.1 &&& exceptMask != 0 then none else some d.1
  | n+1 => do
    let d := row (s &&& (2^width-1))
    if d.2 == 0 || d.1 &&& exceptMask != 0 then none else
    let u ← common width row exceptMask (s >>> width) n
    some (d.1 &&& u)

def request (width : Nat) (row : Nat → Nat × Nat) (s k a b : Nat) : Nat × Nat :=
  match reserve width row s a with
  | none => (0,0)
  | some r =>
    if b != 0 && r.2+1 < k then (0,0) else
    match common width row r.1 (s >>> (width*a)) b with
    | none => (0,0)
    | some mask => (mask,s >>> (width*(a+b+1)))

end Query

namespace Masks
variable (m : Masks)

/-- A zero lower bound indicates an invalid hint. -/
def demand (live opts : Nat) (seen : Nat × Nat) (tag : Nat) : Nat × Nat :=
  let v := 2^m.dim
  let w := v+(m.dim+m.dim)
  if tag < v then
    if live.testBit tag then (lookup tag m.through &&& opts,1) else (0,0)
  else if tag < w then
    if seen.2.testBit (tag-v) then (0,0) else (lookup (tag-v) m.signs &&& opts,1)
  else if tag < w+(m.dim+m.dim) then
    if seen.1.testBit (tag-w) then (0,0) else (lookup (tag-w) m.signs &&& opts,2)
  else (0,0)

def remaining (L : List Nat) :=
  L.foldr (fun c v => v &&& (cubeMask m.dim ^^^ m.face (m.slot c))) (cubeMask m.dim)

def clipped (L : List Nat) (i s : Nat) :=
  match L[i]? with
  | none => (0,0)
  | some c =>
    let privateMask := m.face (m.slot c) &&& m.remaining (L.erase c)
    if m.hull privateMask == c then (0,0) else (0,s)

def query (read : Nat → Query) (L : List Nat) (live opts s k : Nat) :=
  let row := m.demand live opts (L.foldl tally (0,0))
  match read s with
  | .clipped i rest => m.clipped L i rest
  | .single tag rest =>
    let d := row tag
    if d.2 == 0 then (0,0) else (d.1,rest)
  | .group width a b rest => Query.request width row rest k a b

def grid (db : Nat → Nat) (read : Nat → Query) (certify : List Nat → Nat → Nat) : Grid :=
  ⟨m.dim,m.size,m.slot,m.code,m.face,db,m.first,m.hull,m.query read,certify⟩

structure Checked : Prop where
  positive : 0 < m.dim
  index : ∀ {c}, Valid m.dim c → m.slot c < m.size ∧ m.code (m.slot c) = c
  bounded : ∀ {c}, Valid m.dim c → m.face (m.slot c) < 2^(2^m.dim)
  hit : ∀ {c v}, Valid m.dim c → v < 2^m.dim → ((m.face (m.slot c)).testBit v ↔ Hits m.dim c v)
  hull : IsHull m.dim m.hull
  vertex : ∀ {c v}, Valid m.dim c → v < 2^m.dim → Hits m.dim c v → (m.through v).testBit (m.slot c)
  sign : ∀ {c j}, Valid m.dim c → j < m.dim+m.dim → (m.signs j).testBit (m.slot c) = c.testBit j

end Masks
end Beavers.Small.Cover
