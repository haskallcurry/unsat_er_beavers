import Beavers.CoverData

/-! A finite search on the five-cube. The 232 slots stand for the
non-tautological clauses of width at least two. The low five bits of
a code indicate coordinates fixed to one on the falsifying face. The
next five indicate coordinates fixed to zero. A vertex set uses 32
bits and a set of slots uses 232. -/
namespace Beavers.Small.Cover

def slot (c : Nat) := slots >>> (8*c) &&& 255
def load (t i : Nat) := t >>> (232*i) &&& (2^232-1)
def code (i : Nat) := codes >>> (10*i) &&& 1023
def face (i : Nat) := faces >>> (32*i) &&& 4294967295

/-- An index hint for the lowest set bit. Exhaustiveness follows by
checking that all pending bits are cleared before the fuel runs out. -/
def first (mask : Nat) := index >>> (8 * ((mask ^^^ (mask &&& (mask-1))) % 269)) &&& 255

def axis (live half i : Nat) :=
  if live &&& half == live then 2^i else if live &&& half == 0 then 32 <<< i else 0

/-- Code of the smallest face containing the remaining vertices. -/
def hull (live : Nat) :=
  axis live 0xAAAAAAAA 0 ||| axis live 0xCCCCCCCC 1 ||| axis live 0xF0F0F0F0 2 |||
    axis live 0xFF00FF00 3 ||| axis live 0xFFFF0000 4

/-- Check a decision tree in preorder. Each node uses four bits.
A leaf names an input. An invalid leaf costs more than the budget. -/
def testTree (L : List Nat) (path stream : Nat) : Nat → Nat × Nat
  | 0 => (11,0)
  | n+1 =>
    let j := stream &&& 15
    if j < 5 then
      let x := testTree L (path ||| 2^j) (stream >>> 4) n
      let y := testTree L (path ||| 2^(5+j)) x.2 n
      (x.1 + y.1 + 1,y.2)
    else
      match L[j-5]? with
      | none => (11,0)
      | some c => (if c &&& path == c then 0 else 11,stream >>> 4)

/-- Each candidate is considered once, then excluded from later siblings.
Zero is a failure marker. Other return values carry unused hints. -/
def visit (act : Nat → Nat → Nat → Nat) (todo opts stream : Nat) : Nat → Nat
  | 0 => if todo == 0 then stream else 0
  | n+1 =>
    if todo == 0 then stream else
      let i := first todo
      let new := act i opts stream
      if new == 0 then 0 else
        visit act (todo ^^^ 2^i) (opts ^^^ 2^i) new n

def tally (t : Nat × Nat) (d : Nat) := (t.1 ||| d, t.2 ||| (t.1 &&& d))

/-- With n+1 clauses left, either recover the final face by saturation
or pick an uncovered vertex and branch over all clauses covering it. -/
def search (L : List Nat) (live opts stream : Nat) : Nat → Nat
  | 0 =>
    let c := hull live
    if live == 0 || !opts.testBit (slot c) then stream else
      if (L.foldl tally (c,0)).2 != 1023 then stream else
      if (testTree (c :: L) 0 stream 6).1 ≤ 10 then stream >>> 84 else 0
  | n+1 =>
    if live == 0 then stream else
    let j := stream &&& 31
    if !live.testBit j then 0 else
    let todo := load through j &&& opts
    visit (fun i a b =>
      search (code i :: L) (live &&& (4294967295 ^^^ face i)) (a &&& load db i) b n)
      todo opts (stream >>> 5) 32

def uncovered (L : List Nat) :=
  L.foldr (fun c m => m &&& (4294967295 ^^^ face (slot c))) 4294967295

def allowed (L : List Nat) :=
  L.foldr (fun c m => m &&& load db (slot c)) (2^232-1)

def check (L : List Nat) (stream : Nat) : Bool :=
  search L (uncovered L) (allowed L) stream 4 == 1

end Beavers.Small.Cover
