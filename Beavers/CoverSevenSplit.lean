import Beavers.CoverAnchor
import Beavers.CoverSevenSound

/-! Split a large search into independent batches. Pick an uncovered
vertex. Each admissible clause through it is accompanied by a signed
permutation preserving the already selected set. It suffices to check
one branch for each distinct image under those permutations. -/
namespace Beavers.Small.Cover.Seven

abbrev Solved := Handles 7 10 15

def Children (R cs : List Nat) := ∀ c ∈ cs, Solved (c :: R)

theorem Children.append {R xs ys} (a : Children R xs) (b : Children R ys) :
    Children R (xs ++ ys) := by
  intro c m
  rcases List.mem_append.mp m with t | t
  · exact a c t
  exact b c t

theorem Solved.only {c R} (h : Solved (c :: R)) : Children R [c] := by
  intro d m
  have := List.mem_singleton.mp m
  rwa [this]

/-- Independently check the search below each selected clause. -/
def batch (R : List Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | c :: cs, t :: ts =>
    decide ((c :: R).Nodup) && grid.check (8-R.length) (c :: R) t && batch R cs ts
  | _, _ => false

theorem batch_ok {R cs} (streams : List Nat) (small : R.length ≤ 8)
    (ok : batch R cs streams) : Children R cs := by
  induction cs generalizing streams with
  | nil => simp [Children]
  | cons c cs ih =>
    cases streams with
    | nil => contradiction
    | cons t ts =>
      simp only [batch,Bool.and_eq_true,decide_eq_true_eq] at ok
      intro d m
      rcases List.mem_cons.mp m with rfl | a
      · intro F A L B h b len sub
        apply verified.solve (h.target b) (fun _ x => h.supplied b x) _ sub ok.1.1 ok.1.2
        rw [List.length_map,List.length_cons,len]
        omega
      exact ih ts ok.2 d a

/-- Each permutation uses seven 3-bit indices and seven signs. -/
def unpack (w : Nat) : Change :=
  ⟨fun i => (w >>> (3*i)) &&& 7, fun i => w.testBit (21+i),false⟩

def goodImage (R cs : List Nat) (i : Nat) (r : Change) :=
  r.Good 7 ∧ (∀ c ∈ R, c ∈ R.map (r.trans 7)) ∧ r.trans 7 (code i) ∈ cs

instance (R cs i r) : Decidable (goodImage R cs i r) := by
  unfold goodImage
  infer_instance

def image (R cs : List Nat) (i _ s : Nat) :=
  lookup (s &&& (2^28-1)) fun w =>
    if goodImage R cs i (unpack w) then s >>> 28 else 0

def checkSplit (R cs : List Nat) (v moves : Nat) :=
  decide (v < 128) && (grid.uncovered R).testBit v &&
    visit first (image R cs) (through v &&& grid.allowed R) (grid.allowed R) moves 128 == 1

theorem split_ok {R cs} (v moves : Nat) (all : Children R cs)
    (ok : checkSplit R cs v moves) : Solved R := by
  intro F A L B h b len sub
  simp only [checkSplit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  let T := F.map (encode 7 B)
  have target : Target grid.d T := h.target b
  obtain ⟨d,m,t⟩ := target.cover v ok.1.1
  have out : d ∉ R := fun e => (verified.open_iff target sub ok.1.1).mp ok.1.2 _ e t
  have a := verified.initial target sub d m out
  have hit := candidates_hit (index_ok (target.valid d m)).1 (fun _ => sign (target.valid d m)) t
  have nz := fun e => (by decide : (1 : Nat) ≠ 0) (ok.2.symm.trans e)
  apply visit_ok (P := fun i => i = slot d) (R := fun i => i = slot d)
    ⟨_,rfl⟩ (fun _ => id) _ _ nz
  · rintro _ rfl
    exact a
  · rintro _ rfl
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨hit,a⟩
  rintro _ _ s rfl pass _
  simp only [image,lookup_eq] at pass
  split at pass
  · rename_i valid
    obtain ⟨g,fixed,choice⟩ := valid
    rw [(index_ok (target.valid _ m)).2] at choice
    let r := unpack (s &&& (2^28-1))
    have mem (c) (p : c ∈ T) : r.trans 7 c ∈ F.map (encode 7 (r.act B)) := by
      obtain ⟨C,u,e⟩ := List.mem_map.mp p
      rw [← e,← Change.apply_code g]
      exact List.mem_map_of_mem u
    apply all _ choice h (Change.basis g b) len
    refine List.cons_subset.mpr ⟨mem _ m,?_⟩
    intro c p
    obtain ⟨e,u,f⟩ := List.mem_map.mp (fixed c p)
    exact f ▸ mem e (sub u)
  contradiction

end Beavers.Small.Cover.Seven
