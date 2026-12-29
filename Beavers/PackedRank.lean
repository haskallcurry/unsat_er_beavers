import Beavers.Certificate
import Beavers.BitTiles

/-! Check the three inequalities for a rank table simultaneously at all
clause codes. Four bit planes represent the four-bit weights. The same
Boolean circuits run on one code in the correctness proof and on an
entire table in the kernel. -/
namespace Beavers.Certificate.Packed

private structure Quad (α : Type) where
  a : α
  b : α
  c : α
  d : α

local instance : AndOp Bool := ⟨Bool.and⟩
local instance : OrOp Bool := ⟨Bool.or⟩
local instance : XorOp Bool := ⟨Bool.xor⟩

section
variable {α : Type} [AndOp α] [OrOp α] [XorOp α]

private def choose (a b prev : α) : α :=
  let diff := a ^^^ b
  (diff &&& a) ||| (prev &&& (prev ^^^ diff))

private def gt (x y : Quad α) : α :=
  choose x.d y.d (choose x.c y.c (choose x.b y.b (x.a &&& (x.a ^^^ y.a))))

private def carry (a b r : α) : α := (a &&& b) ||| ((a ^^^ b) &&& r)

/-- Saturating addition. An overflow sets all four output bits. -/
private def add (x y : Quad α) : Quad α :=
  let u := x.a &&& y.a
  let v := carry x.b y.b u
  let w := carry x.c y.c v
  let f := carry x.d y.d w
  ⟨(x.a ^^^ y.a) ||| f, (x.b ^^^ y.b ^^^ u) ||| f,
    (x.c ^^^ y.c ^^^ v) ||| f, (x.d ^^^ y.d ^^^ w) ||| f⟩

private def bad (x a b : Quad α) : α :=
  gt a x ||| gt b x ||| gt x (add a b)

end

private def scalar (x : Nat) : Quad Bool :=
  ⟨x.testBit 0,x.testBit 1,x.testBit 2,x.testBit 3⟩

set_option maxHeartbeats 6000000 in
private theorem scalar_ok : ∀ x ∈ List.range 16, ∀ a ∈ List.range 16, ∀ b ∈ List.range 16,
    bad (scalar x) (scalar a) (scalar b) = false → a ≤ x ∧ b ≤ x ∧ x ≤ a+b := by
  decide +kernel

private def atCode (x : Quad Nat) (c : Nat) : Quad Bool :=
  ⟨x.a.testBit (4*c),x.b.testBit (4*c),x.c.testBit (4*c),x.d.testBit (4*c)⟩

private theorem bit_bad (x a b : Quad Nat) (c : Nat) :
    (bad x a b).testBit (4*c) = bad (atCode x c) (atCode a c) (atCode b c) := by
  simp only [bad,gt,choose,add,carry,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor]
  rfl

private def columns (w : Nat) : Quad Nat := ⟨w,w >>> 1,w >>> 2,w >>> 3⟩

private theorem columns_ok (w c : Nat) :
    atCode (columns w) c = scalar (rank w c) := by
  have r : rank w c = (w >>> (4*c)) % 2^4 := rfl
  simp only [r,atCode,columns,scalar,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [Nat.add_comm]

/-- Every fourth bit starts a weight. The low half of each block
corresponds to clauses missing literal i. -/
private def lanes (N : Nat) := tile 4 1 (2*N)
private def low (N i : Nat) := absent 4 (2*N) i

private theorem lane_bit {N c : Nat} (h : c < 2^(2*N)) :
    (lanes N).testBit (4*c) := by
  rw [lanes,tile_bit (by decide : 1 < 2^4) (Nat.mul_lt_mul_of_pos_left h (by decide)),
    Nat.mul_mod_right]
  rfl

private theorem next_code {N c i : Nat} (h : c < 2^(2*N)) (t : i < 2*N) :
    c ||| 2^i = if (low N i).testBit (4*c) then c+2^i else c := by
  have eq := absent_bit h t (by decide : 0 < 4)
  simp only [Nat.add_zero] at eq
  rw [low,eq]
  cases f : c.testBit i
  · exact set_digit f
  · change c ||| 2^i = c
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or,Nat.testBit_two_pow]
    by_cases b : i = j
    · subst j; simp [f]
    · simp [b]

private def pull (N i x : Nat) :=
  let m := low N i
  (m &&& (x >>> (4*2^i))) ||| (x &&& (x ^^^ m))

private def branch (N i : Nat) (x : Quad Nat) : Quad Nat :=
  ⟨pull N i x.a,pull N i x.b,pull N i x.c,pull N i x.d⟩

private theorem branch_ok {N c i : Nat}
    (m : c ∈ List.range (2^(2*N))) (t : i < 2*N) (x : Quad Nat) :
    atCode (branch N i x) c = atCode x (c ||| 2^i) := by
  have eq := next_code (List.mem_range.mp m) t
  have e (z : Nat) : (pull N i z).testBit (4*c) = z.testBit (4*(c ||| 2^i)) := by
    rw [eq]
    cases h : (low N i).testBit (4*c) <;>
      simp [pull,h,Nat.mul_add,Nat.add_comm]
  simp only [atCode,branch,e]

def check (N w : Nat) : Bool :=
  let x := columns w
  (List.range N).all fun i =>
    (lanes N &&& bad x (branch N (2*i) x) (branch N (2*i+1) x)) == 0

theorem check_ok {N w : Nat} (t : check N w) : Admissible N w := by
  intro c m i u
  have hi := List.mem_range.mp u
  have e := eq_of_beq (List.all_eq_true.mp t i u)
  have a := congrArg (fun z : Nat => z.testBit (4*c)) e
  have r (v) : rank w v ∈ List.range 16 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  apply scalar_ok _ (r c) _ (r _) _ (r _)
  simpa only [Nat.testBit_and,lane_bit (List.mem_range.mp m),Bool.true_and,bit_bad,
    branch_ok m (show 2*i < 2*N by omega),
    branch_ok m (show 2*i+1 < 2*N by omega),columns_ok,Nat.zero_testBit] using a

/- Only the generators of each downward-closed set of faces need to
be stored. Reconstruct the weights by minimizing over decision trees.
The functions below just propose a table. Its admissibility is always
checked separately by check_ok. -/

private def extend (N i u : Nat) :=
  u ||| ((u &&& low N i) <<< (4*2^i))

private def initial (N : Nat) (codes : List Nat) : Quad Nat :=
  let single := codes.foldl (fun u c => u ||| (1 <<< (4*c))) 0
  let allowed := (List.range (2*N)).foldl (fun u i => extend N i u) single
  let live := (List.range N).foldl
    (fun u i => u &&& (low N (2*i) ||| low N (2*i+1))) (lanes N)
  let rest := live &&& (live ^^^ allowed)
  ⟨live,rest,rest,rest⟩

private def lower (N : Nat) (x : Quad Nat) (i : Nat) : Quad Nat :=
  let y := add (branch N (2*i) x) (branch N (2*i+1) x)
  let m := gt x y
  let pick (a b : Nat) := a ^^^ (m &&& (a ^^^ b))
  ⟨pick x.a y.a,pick x.b y.b,pick x.c y.c,pick x.d y.d⟩

def weights (N : Nat) (codes : List Nat) : Nat :=
  let x := (List.range N).foldl (fun u _ => (List.range N).foldl (lower N) u) (initial N codes)
  x.a ||| (x.b <<< 1) ||| (x.c <<< 2) ||| (x.d <<< 3)

end Beavers.Certificate.Packed
