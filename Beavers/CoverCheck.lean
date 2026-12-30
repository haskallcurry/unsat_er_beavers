/-! Finite cover certificates. A low bit j fixes coordinate j to
one on the falsifying face. Bit d+j fixes it to zero. A vertex set
uses one bit per assignment. A candidate set uses one bit per clause.
The data tables, branching choices and leaf certificates are verified
separately for each dimension. -/
namespace Beavers.Small.Cover

def Valid (d c : Nat) : Prop :=
  c < 2^(d+d) ∧ c ≠ 0 ∧ ∀ j ∈ List.range d,
    (c.testBit j → c.testBit (d+j) = false) ∧ c ≠ 2^j ∧ c ≠ 2^(d+j)

def Hits (d c v : Nat) : Prop :=
  ∀ j ∈ List.range d, (c.testBit j → v.testBit j = true) ∧
    (c.testBit (d+j) → v.testBit j = false)

instance (d c) : Decidable (Valid d c) := by unfold Valid; infer_instance
instance (d c v) : Decidable (Hits d c v) := by unfold Hits; infer_instance

/-- Each missing literal can be true somewhere among the private
vertices of the clause. -/
def Spans (d c : Nat) (P : Nat → Prop) : Prop :=
  ∀ j ∈ List.range d,
    (c.testBit j = false → ∃ v < 2^d, P v ∧ v.testBit j = false) ∧
    (c.testBit (d+j) = false → ∃ v < 2^d, P v ∧ v.testBit j = true)

theorem Spans.mono {d c P Q} (h : Spans d c P) (sub : ∀ v < 2^d, P v → Q v) :
    Spans d c Q := by
  intro j m
  obtain ⟨p,q⟩ := h j m
  constructor
  · intro n
    obtain ⟨v,a,b,e⟩ := p n
    exact ⟨v,a,sub _ a b,e⟩
  · intro n
    obtain ⟨v,a,b,e⟩ := q n
    exact ⟨v,a,sub _ a b,e⟩

def Private (d : Nat) (T : List Nat) (c v : Nat) : Prop :=
  Hits d c v ∧ ∀ j ∈ T, j ≠ c → ¬ Hits d j v

structure Target (d : Nat) (T : List Nat) : Prop where
  nd : T.Nodup
  valid : ∀ c ∈ T, Valid d c
  cover : ∀ v < 2^d, ∃ c ∈ T, Hits d c v
  spans : ∀ c ∈ T, Spans d c (Private d T c)
  twice : ∀ j < d+d, ∃ c ∈ T, ∃ e ∈ T, c ≠ e ∧ c.testBit j ∧ e.testBit j

def cubeMask (d : Nat) := 2^(2^d) - 1

structure Grid where
  d : Nat
  size : Nat
  slot : Nat → Nat
  code : Nat → Nat
  face : Nat → Nat
  allowedWith : Nat → Nat
  first : Nat → Nat
  hull : Nat → Nat
  query : List Nat → Nat → Nat → Nat → Nat → Nat × Nat
  certify : List Nat → Nat → Nat

/-- Check a decision tree in preorder using a fixed number of bits per node.
A leaf names an input. An invalid leaf costs more than the budget. -/
def testTree (d cost width : Nat) (L : List Nat) (path stream : Nat) : Nat → Nat × Nat
  | 0 => (cost+1,0)
  | n+1 =>
    let j := stream &&& (2^width-1)
    if j < d then
      let x := testTree d cost width L (path ||| 2^j) (stream >>> width) n
      let y := testTree d cost width L (path ||| 2^(d+j)) x.2 n
      (x.1 + y.1 + 1,y.2)
    else
      match L[j-d]? with
      | none => (cost+1,0)
      | some c => (if c &&& path == c then 0 else cost+1,stream >>> width)

def tally (t : Nat × Nat) (c : Nat) := (t.1 ||| c, t.2 ||| (t.1 &&& c))

/-- Each candidate is considered once, then excluded from later siblings.
Zero is a failure marker. Other return values carry unused hints. -/
def visit (first : Nat → Nat) (act : Nat → Nat → Nat → Nat) (todo opts stream : Nat) :
    Nat → Nat
  | 0 => if todo == 0 then stream else 0
  | n+1 =>
    if todo == 0 then stream else
      let i := first todo
      let new := act i opts stream
      if new == 0 then 0 else
        visit first act (todo ^^^ 2^i) (opts ^^^ 2^i) new n

namespace Grid

/-- With n+1 clauses left, either recover the final face by saturation
or use a checked query to select a set of possible next clauses. -/
def search (g : Grid) (L : List Nat) (live opts stream : Nat) : Nat → Nat
  | 0 =>
    let c := g.hull live
    if live == 0 || !opts.testBit (g.slot c) then stream else
      if (L.foldl tally (c,0)).2 != 2^(g.d+g.d)-1 then stream else
        g.certify (c :: L) stream
  | n+1 =>
    if live == 0 then stream else
    let a := g.query L live opts stream (n+2)
    if a.2 == 0 then 0 else
    visit g.first (fun i a b =>
      search g (g.code i :: L) (live &&& (cubeMask g.d ^^^ g.face i)) (a &&& g.allowedWith i) b n)
      a.1 opts a.2 128

def uncovered (g : Grid) (L : List Nat) :=
  L.foldr (fun c m => m &&& (cubeMask g.d ^^^ g.face (g.slot c))) (cubeMask g.d)

def allowed (g : Grid) (L : List Nat) :=
  L.foldr (fun c m => m &&& g.allowedWith (g.slot c)) (2^g.size-1)

def check (g : Grid) (n : Nat) (L : List Nat) (stream : Nat) : Bool :=
  g.search L (g.uncovered L) (g.allowed L) stream n == 1

end Grid
end Beavers.Small.Cover
