import Beavers.CoverCheck
import Beavers.Degree

/-! Interpretation of the leaf certificates. A bit in a path means
the corresponding literal has been made false. -/
namespace Beavers.Small.Cover

def Extends (B : Nat → Lit) (A R : Clause) (path : Nat) : Prop :=
  Below A R ∧ ∀ j < 5, (path.testBit j → R (flip (B j))) ∧ (path.testBit (5+j) → R (B j))

def Supplied (B : Nat → Lit) (F : CNF) (A : Clause) (c : Nat) : Prop :=
  ∃ C ∈ F, ∀ R, Extends B A R c → Below C R

private theorem Extends.leaf {B A R path c}
    (h : Extends B A R path) (sub : c &&& path = c) : Extends B A R c := by
  refine ⟨h.1,fun j m => ?_⟩
  have t (i) (p : c.testBit i) : path.testBit i := by
    have := congrArg (fun w : Nat => w.testBit i) sub
    simpa [Nat.testBit_and,p] using this
  exact ⟨fun p => (h.2 j m).1 (t _ p),fun p => (h.2 j m).2 (t _ p)⟩

private theorem Extends.low {B A R path i}
    (h : Extends B A R path) (a : i < 5) :
    Extends B A (add (flip (B i)) R) (path ||| 2^i) := by
  refine ⟨fun _ p => Or.inr (h.1 _ p),fun j m => ?_⟩
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (p | rfl)
    · exact Or.inr ((h.2 j m).1 p)
    · exact Or.inl rfl
  · rintro (p | p)
    · exact Or.inr ((h.2 j m).2 p)
    · omega

private theorem Extends.high {B A R path i}
    (h : Extends B A R path) : Extends B A (add (B i) R) (path ||| 2^(5+i)) := by
  refine ⟨fun _ p => Or.inr (h.1 _ p),fun j m => ?_⟩
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (p | p)
    · exact Or.inr ((h.2 j m).1 p)
    · omega
  · rintro (p | p)
    · exact Or.inr ((h.2 j m).2 p)
    · exact Or.inl (congrArg B (by omega))

theorem testTree_sound {B A F L stream} (sup : ∀ c ∈ L, Supplied B F A c)
    (cheap : (testTree L 0 stream 6).1 ≤ 10) : Prove F A 10 := by
  have aux {path stream R n} (e : Extends B A R path) (small : (testTree L path stream n).1 ≤ 10) :
      Prove F R (testTree L path stream n).1 := by
    induction n generalizing path R stream with
    | zero => simp [testTree] at small
    | succ n ih =>
      rw [testTree] at small ⊢
      simp only at small ⊢
      split at small
      · rename_i h
        simp only [h,↓reduceIte]
        let i := stream &&& 15
        let nxt := (testTree L (path ||| 2^i) (stream >>> 4) n).2
        exact split (ih (stream := nxt) (e.high (i := i)) (by unfold nxt i; omega))
          (ih (stream := stream >>> 4) (e.low (i := stream &&& 15) h) (by omega)) (by unfold nxt i; omega)
      · rename_i h
        simp only [h,↓reduceIte]
        split at small
        · contradiction
        · rename_i c m
          obtain ⟨C,d,t⟩ := sup c (List.mem_of_getElem? m)
          have a : c &&& path = c := by
            by_cases p : c &&& path = c
            · exact p
            simp [p] at small
          exact Prove.leaf d (t _ (e.leaf a))
  exact (aux ⟨fun _ p => p,by simp⟩ cheap).mono cheap

end Beavers.Small.Cover
