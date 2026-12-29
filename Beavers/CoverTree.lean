import Beavers.CoverCheck
import Beavers.Degree

/-! Interpretation of the leaf certificates. A bit in a path means
the corresponding literal has been made false. -/
namespace Beavers.Small.Cover

def Extends (d : Nat) (B : Nat → Lit) (A R : Clause) (path : Nat) : Prop :=
  Below A R ∧ ∀ j < d, (path.testBit j → R (flip (B j))) ∧ (path.testBit (d+j) → R (B j))

def Supplied (d : Nat) (B : Nat → Lit) (F : CNF) (A : Clause) (c : Nat) : Prop :=
  ∃ C ∈ F, ∀ R, Extends d B A R c → Below C R

private theorem Extends.leaf {d B A R path c}
    (h : Extends d B A R path) (sub : c &&& path = c) : Extends d B A R c := by
  refine ⟨h.1,fun j m => ?_⟩
  have t (i) (p : c.testBit i) : path.testBit i := by
    have := congrArg (fun w : Nat => w.testBit i) sub
    simpa [Nat.testBit_and,p] using this
  exact ⟨fun p => (h.2 j m).1 (t _ p),fun p => (h.2 j m).2 (t _ p)⟩

private theorem Extends.low {d B A R path i}
    (h : Extends d B A R path) (a : i < d) :
    Extends d B A (add (flip (B i)) R) (path ||| 2^i) := by
  refine ⟨fun _ p => Or.inr (h.1 _ p),fun j m => ?_⟩
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (p | rfl)
    · exact Or.inr ((h.2 j m).1 p)
    · exact Or.inl rfl
  · rintro (p | p)
    · exact Or.inr ((h.2 j m).2 p)
    · omega

private theorem Extends.high {d B A R path i}
    (h : Extends d B A R path) : Extends d B A (add (B i) R) (path ||| 2^(d+i)) := by
  refine ⟨fun _ p => Or.inr (h.1 _ p),fun j m => ?_⟩
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (p | p)
    · exact Or.inr ((h.2 j m).1 p)
    · omega
  · rintro (p | p)
    · exact Or.inr ((h.2 j m).2 p)
    · exact Or.inl (congrArg B (by omega))

theorem testTree_at {d cost width B A F L stream n path R}
    (sup : ∀ c ∈ L, Supplied d B F A c)
    (e : Extends d B A R path) (cheap : (testTree d cost width L path stream n).1 ≤ cost) :
    Prove F R (testTree d cost width L path stream n).1 := by
    induction n generalizing path R stream with
    | zero => simp [testTree] at cheap; omega
    | succ n ih =>
      rw [testTree] at cheap ⊢
      simp only at cheap ⊢
      split at cheap
      · rename_i h
        simp only [h,↓reduceIte]
        let i := stream &&& (2^width-1)
        let nxt := (testTree d cost width L (path ||| 2^i) (stream >>> width) n).2
        exact split (ih (stream := nxt) (e.high (i := i)) (by unfold nxt i; omega))
          (ih (stream := stream >>> width) (e.low (i := stream &&& (2^width-1)) h) (by omega)) (by unfold nxt i; omega)
      · rename_i h
        simp only [h,↓reduceIte]
        split at cheap
        · omega
        · rename_i c m
          obtain ⟨C,b,t⟩ := sup c (List.mem_of_getElem? m)
          have a : c &&& path = c := by
            by_cases p : c &&& path = c
            · exact p
            simp [p] at cheap; omega
          exact Prove.leaf b (t _ (e.leaf a))

theorem testTree_sound {d cost width B A F L stream n}
    (sup : ∀ c ∈ L, Supplied d B F A c)
    (cheap : (testTree d cost width L 0 stream n).1 ≤ cost) : Prove F A cost :=
  (testTree_at sup ⟨fun _ p => p,by simp⟩ cheap).mono cheap

/-- A proof may first derive some clauses by small trees and then use
them repeatedly as leaves of the final tree. A path need only specify
a weakening of the actual derived clause. -/
def chain (d cost levels : Nat) (L : List Nat) (stream : Nat) : List Nat → Nat
  | [] => (testTree d cost 5 L 0 stream levels).1
  | c :: cs =>
    let t := testTree d cost 5 L c stream levels
    t.1 + chain d cost levels (c :: L) t.2 cs

theorem chain_sound {d cost B A F L stream n cs}
    (sup : ∀ c ∈ L, Supplied d B F A c)
    (cheap : chain d cost n L stream cs ≤ cost) : Prove F A cost := by
  suffices aux : Prove F A (chain d cost n L stream cs) from aux.mono cheap
  induction cs generalizing F L stream with
  | nil => exact testTree_at sup ⟨fun _ p => p,by simp⟩ cheap
  | cons c cs ih =>
    rw [chain] at cheap ⊢
    let R : Clause := fun j => ∀ V, Extends d B A V c → V j
    have e : Extends d B A R c :=
      ⟨fun j t V u => u.1 j t,fun j a =>
       ⟨fun q V u => (u.2 j a).1 q,fun q V u => (u.2 j a).2 q⟩⟩
    obtain ⟨G,r,D,z,b,t,h⟩ := testTree_at (cost := cost) (width := 5) (n := n) (stream := stream)
      sup e (by omega)
    have more : ∀ k ∈ c :: L, Supplied d B G A k := by
      intro k a
      rcases List.mem_cons.mp a with rfl | m
      · exact ⟨_,b,fun V u j p => t j p V u⟩
      obtain ⟨C,m,v⟩ := sup k m
      exact ⟨C,z.subset m,v⟩
    obtain ⟨H,j,C,w,x,v,p⟩ := ih (stream := (testTree d cost 5 L c stream n).2) more (by omega)
    exact ⟨H,r+j,C,z.trans w,x,v,by omega⟩

end Beavers.Small.Cover
