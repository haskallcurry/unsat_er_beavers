import Beavers.CoverDemand
import Beavers.CoverHull

/-! A selected clause must retain a private vertex for every literal
absent from it. If only a few such vertices remain, discard all candidate
clauses covering every one of them before answering a demand query. -/
namespace Beavers.Small.Cover.Masks

variable (g : Masks)

/-- Intersect the rows of up to four vertices. Incomplete enumeration
returns zero. Soundness does not depend on the choice of first bit. -/
def commonRows (vertices : Nat) : Nat → Nat
  | 0 => if vertices == 0 then 2^g.size-1 else 0
  | k+1 =>
    if vertices == 0 then 2^g.size-1 else
      let i := g.first vertices
      g.through i &&& commonRows (vertices ^^^ 2^i) k

/-- An index into the list of selected clauses and a missing literal. -/
def blocked (half : Nat → Nat) (L : List Nat) (i j : Nat) : Nat :=
  match L[i]? with
  | none => 0
  | some c =>
    if c.testBit j || j ≥ g.dim+g.dim then 0 else
      let col := if j < g.dim then cubeMask g.dim ^^^ half j else half (j-g.dim)
      let vertices := g.face (g.slot c) &&& g.remaining (L.erase c) &&& col
      g.commonRows vertices 4

def protect (half : Nat → Nat) (L : List Nat) (opts s : Nat) : Nat → Nat
  | 0 => opts
  | k+1 =>
    let a := s &&& 255
    let mask := g.blocked half L (a/(g.dim+g.dim)) (a%(g.dim+g.dim))
    (opts &&& ((2^g.size-1) ^^^ mask)) &&& protect half L opts (s >>> 8) k

/-- Prefix a query by 1 to 64 exclusion hints, or leave it unchanged. -/
def guarded (half : Nat → Nat) (read : Nat → Query) (L : List Nat) (live opts s k : Nat) :=
  lookup (s &&& 255) fun a =>
    if a < 192 then g.query read L live opts s k else
      let n := a-191
      g.query read L live (g.protect half L opts (s >>> 8) n) (s >>> (8*(n+1))) k

def protectedGrid (half : Nat → Nat) (db : Nat → Nat) (read : Nat → Query)
    (certify : List Nat → Nat → Nat) : Grid :=
  { g.grid db read certify with query := g.guarded half read }

structure Exact (half : Nat → Nat) : Prop where
  axes : ∀ i < g.dim, ∀ v < 2^g.dim, (half i).testBit v = v.testBit i
  row : ∀ {c v}, Valid g.dim c → v < 2^g.dim → (g.through v).testBit (g.slot c) → Hits g.dim c v

variable {g} {half : Nat → Nat} {T L : List Nat} {db read certify}
    (exact : g.Exact half) (tab : Tables (g.grid db read certify))
    (h : Target g.dim T) (sub : L ⊆ T) (nd : L.Nodup)

private theorem row_sub {mask v i : Nat} (p : mask.testBit v) {k}
    (q : (g.commonRows mask k).testBit i) : (g.through v).testBit i := by
  induction k generalizing mask with
  | zero =>
    rw [commonRows] at q
    split at q
    · simp_all
    simp at q
  | succ k ih =>
    rw [commonRows] at q
    split at q
    · simp_all
    rw [Nat.testBit_and,Bool.and_eq_true] at q
    by_cases e : g.first mask = v
    · exact e ▸ q.1
    exact ih (by simp [Nat.testBit_xor,p,e]) q.2

include exact tab h sub nd

private theorem blocked_miss {d} (m : d ∈ T) (u : d ∉ L) (i j) :
    (g.blocked half L i j).testBit (g.slot d) = false := by
  rw [blocked]
  split
  · simp
  rename_i c atIndex
  split
  · simp
  rename_i good
  have a : c ∈ L := List.mem_of_getElem? atIndex
  have b := h.spans _ (sub a)
  have miss : c.testBit j = false ∧ j < g.dim+g.dim := by simpa using good
  let col := if j < g.dim then cubeMask g.dim ^^^ half j else half (j-g.dim)
  obtain ⟨v,p,z,y⟩ : ∃ v < 2^g.dim, Private g.dim T c v ∧ col.testBit v := by
    by_cases lt : j < g.dim
    · obtain ⟨v,p,z,t⟩ := (b j (List.mem_range.mpr lt)).1 miss.1
      exact ⟨v,p,z,by simp [col,lt,Nat.testBit_xor,univ p,exact.axes j lt v p,t]⟩
    have le : j-g.dim < g.dim := by omega
    obtain ⟨v,p,z,t⟩ := (b _ (List.mem_range.mpr le)).2
      (by rw [Nat.add_sub_of_le (by omega : g.dim ≤ j)]; exact miss.1)
    exact ⟨v,p,z,by simp [col,lt,exact.axes _ le v p,t]⟩
  have free : (g.remaining (L.erase c)).testBit v :=
    (tab.open_iff h (List.Subset.trans List.erase_subset sub) p).mpr (by
      intro e r
      exact z.2 e (sub (List.mem_of_mem_erase r)) (fun eq => nd.not_mem_erase (eq ▸ r)))
  have live : (g.face (g.slot c) &&& g.remaining (L.erase c) &&& col).testBit v := by
    rw [Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨(tab.hit (h.valid _ (sub a)) p).mpr z.1,free⟩,y⟩
  exact Bool.eq_false_iff.mpr fun t =>
    z.2 d m (fun e => u (e.symm ▸ a)) (exact.row (h.valid _ m) p (row_sub live t))

private theorem protect_ok {opts : Nat} (active : ∀ d ∈ T, d ∉ L → opts.testBit (g.slot d))
    (s k : Nat) : ∀ d ∈ T, d ∉ L → (g.protect half L opts s k).testBit (g.slot d) := by
  intro d m u
  induction k generalizing s with
  | zero => exact active _ m u
  | succ k ih =>
    rw [protect]
    have small : g.slot d < g.size := (tab.index (h.valid _ m)).1
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      decide_eq_true small,active _ m u,
      blocked_miss exact tab h sub nd m u,ih,Bool.true_and]
    rfl

omit tab h sub nd in
theorem protected_ok {cost} (a : Verified (g.grid db read certify) cost) :
    Verified (g.protectedGrid half db read certify) cost := by
  refine ⟨⟨a.positive,a.index,a.bounded,a.hit,a.hull⟩,a.pair,?_,a.leaf⟩
  intro T L opts stream k h sub nd len active pass
  simp only [protectedGrid,guarded,lookup_eq] at pass ⊢
  split at pass <;> rename_i b <;> simp only [b,↓reduceIte]
  · exact a.choose h sub nd len active pass
  exact a.choose h sub nd len (protect_ok exact a.toTables h sub nd active _ _) pass

end Beavers.Small.Cover.Masks
