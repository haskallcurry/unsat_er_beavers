import Beavers.CoverSix

/-! A query describes a necessary condition on the clauses yet to be
chosen. An uncovered vertex needs one clause. A missing literal needs
two, and a literal seen only once needs one more. -/
namespace Beavers.Small.Cover.Six

/-- Return a mask of candidates and a lower bound on how many are
needed. A zero lower bound indicates an invalid hint. -/
def demand (live opts : Nat) (seen : Nat × Nat) (tag : Nat) : Nat × Nat :=
  if tag < 64 then
    if live.testBit tag then (load through tag &&& opts,1) else (0,0)
  else if tag < 76 then
    if seen.2.testBit (tag-64) then (0,0) else (load literals (tag-64) &&& opts,1)
  else if tag < 88 then
    if seen.1.testBit (tag-76) then (0,0) else (load literals (tag-76) &&& opts,2)
  else (0,0)

/-- Add the demands of pairwise disjoint masks. -/
def reserve (row : Nat → Nat × Nat) (s : Nat) : Nat → Option (Nat × Nat)
  | 0 => some (0,0)
  | n+1 => do
    let d := row (s &&& 127)
    if d.2 == 0 then none else
    let r ← reserve row (s >>> 7) n
    if d.1 &&& r.1 == 0 then some (d.1 ||| r.1,d.2 + r.2) else none

/-- If the reserved slots account for all but one clause, every
demand disjoint from them must be met by that same clause. -/
def common (row : Nat → Nat × Nat) (exceptMask s : Nat) : Nat → Option Nat
  | 0 =>
    let d := row (s &&& 127)
    if d.2 == 0 || d.1 &&& exceptMask != 0 then none else some d.1
  | n+1 => do
    let d := row (s &&& 127)
    if d.2 == 0 || d.1 &&& exceptMask != 0 then none else
    let u ← common row exceptMask (s >>> 7) n
    some (d.1 &&& u)

def remaining (L : List Nat) :=
  L.foldr (fun c m => m &&& (cubeMask 6 ^^^ face (slot c))) (cubeMask 6)

def clipped (L : List Nat) (s : Nat) :=
  match L[s >>> 3 &&& 7]? with
  | none => (0,0)
  | some c =>
    let privateMask := face (slot c) &&& remaining (L.erase c)
    if hull privateMask == c then (0,0) else (0,s >>> 6)

def request (row : Nat → Nat × Nat) (s k a b : Nat) : Nat × Nat :=
  match reserve row s a with
  | none => (0,0)
  | some r =>
    if b != 0 && r.2+1 < k then (0,0) else
    match common row r.1 (s >>> (7*a)) b with
    | none => (0,0)
    | some mask => (mask,s >>> (7*(a+b+1)))

def query (L : List Nat) (live opts s k : Nat) :=
  let a := s &&& 7
  if a == 7 then clipped L s else
  request (demand live opts (L.foldl tally (0,0))) (s >>> 6) k a (s >>> 3 &&& 7)

def grid : Grid := ⟨6,716,slot,code,face,load db,first,hull,query,certify⟩

end Beavers.Small.Cover.Six
