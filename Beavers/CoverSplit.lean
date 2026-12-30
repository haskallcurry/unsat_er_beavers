import Beavers.CoverAnchor
import Beavers.CoverDemand

/-! Split a large search into independent batches. Pick an uncovered
vertex. Each admissible clause through it is accompanied by a signed
permutation preserving the already selected set. It suffices to check
one branch for each distinct image under those permutations.

The initial mask may restrict the search, for example to clauses of
width at least three. In that case the restriction must be justified
in every signed basis. -/
namespace Beavers.Small.Cover

structure Plan where
  grid : Grid
  through : Nat → Nat
  initial : Nat
  clauses : Nat
  cost : Nat

namespace Plan
variable (p : Plan)

def Fits (F : CNF) (L : List Nat) :=
  ∀ {B}, Basis p.grid.d B L → ∀ c ∈ F.map (encode p.grid.d B), p.initial.testBit (p.grid.slot c)

def Solved (R : List Nat) :=
  ∀ {F A L B}, Input F A L → Basis p.grid.d B L → F.length = p.clauses →
    p.Fits F L → R ⊆ F.map (encode p.grid.d B) → Prove F A p.cost

def Children (R cs : List Nat) := ∀ c ∈ cs, p.Solved (c :: R)

structure Sound : Prop where
  verified : Verified p.grid p.cost
  hit : ∀ {c v}, Valid p.grid.d c → v < 2^p.grid.d → Hits p.grid.d c v →
    (p.through v).testBit (p.grid.slot c)

def options (R : List Nat) := p.initial &&& p.grid.allowed R

/-- Independently check the search below each selected clause. -/
def batch (R : List Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | c :: cs, t :: ts =>
    let L := c :: R
    decide L.Nodup &&
      (p.grid.search L (p.grid.uncovered L) (p.options L) t (p.clauses-2-R.length) == 1) &&
      batch R cs ts
  | _, _ => false

/-- Up to seven 3-bit indices and seven signs per permutation. -/
def unpack (w : Nat) : Change :=
  ⟨fun i => (w >>> (3*i)) &&& 7, fun i => w.testBit (21+i),false⟩

def goodImage (R cs : List Nat) (i : Nat) (r : Change) :=
  r.Good p.grid.d ∧ (∀ c ∈ R, c ∈ R.map (r.trans p.grid.d)) ∧
  r.trans p.grid.d (p.grid.code i) ∈ cs

instance (R cs i r) : Decidable (p.goodImage R cs i r) := by
  unfold goodImage
  infer_instance

def image (R cs : List Nat) (i _ s : Nat) :=
  lookup (s &&& (2^28-1)) fun w =>
    if p.goodImage R cs i (unpack w) then s >>> 28 else 0

def checkSplit (R cs : List Nat) (v moves : Nat) :=
  decide (v < 2^p.grid.d) && (p.grid.uncovered R).testBit v &&
    visit p.grid.first (p.image R cs) (p.through v &&& p.options R) (p.options R) moves 128 == 1

variable {p}

theorem Children.append {R xs ys} (a : p.Children R xs) (b : p.Children R ys) :
    p.Children R (xs ++ ys) := by
  intro c m
  rcases List.mem_append.mp m with t | t
  · exact a c t
  exact b c t

theorem Solved.only {c R} (h : p.Solved (c :: R)) : p.Children R [c] := by
  intro d m
  have := List.mem_singleton.mp m
  rwa [this]

variable (sound : p.Sound)
include sound

theorem all_slots {R} (all : p.initial = 2^p.grid.size-1) (checked : p.Solved R) :
    Handles p.grid.d p.clauses p.cost R := by
  intro F A L B h b len sub
  apply checked h b len _ sub
  intro D d c m
  have v := (h.target d).valid _ m
  rw [all,Nat.testBit_two_pow_sub_one,decide_eq_true (sound.verified.index v).1]

theorem batch_ok {R cs} (streams : List Nat) (small : R.length + 2 ≤ p.clauses)
    (ok : p.batch R cs streams) : p.Children R cs := by
  induction cs generalizing streams with
  | nil => simp [Children]
  | cons c cs ih =>
    cases streams with
    | nil => contradiction
    | cons t ts =>
      simp only [batch,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
      intro d m
      rcases List.mem_cons.mp m with rfl | a
      · intro F A L B h b len fits sub
        have nz := fun e => (by decide : (1 : Nat) ≠ 0) (ok.1.2.symm.trans e)
        apply sound.verified.exhaustive (h.target b) (fun _ x => h.supplied b x) _ sub ok.1.1 _ nz
        · rw [List.length_map,List.length_cons,len]
          omega
        · intro e u n
          rw [options,Nat.testBit_and,Bool.and_eq_true]
          exact ⟨fits b _ u,sound.verified.initial (h.target b) sub _ u n⟩
      exact ih ts ok.2 d a

theorem split_ok {R cs} (v moves : Nat) (all : p.Children R cs)
    (ok : p.checkSplit R cs v moves) : p.Solved R := by
  intro F A L B h b len fits sub
  simp only [checkSplit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  let T := F.map (encode p.grid.d B)
  have target : Target p.grid.d T := h.target b
  obtain ⟨d,m,t⟩ := target.cover v ok.1.1
  have out : d ∉ R := fun e => (sound.verified.open_iff target sub ok.1.1).mp ok.1.2 _ e t
  have a : (p.options R).testBit (p.grid.slot d) := by
    rw [options,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨fits b _ m,sound.verified.initial target sub d m out⟩
  have hit := sound.hit (target.valid d m) ok.1.1 t
  have nz := fun e => (by decide : (1 : Nat) ≠ 0) (ok.2.symm.trans e)
  apply visit_ok (P := fun i => i = p.grid.slot d) (R := fun i => i = p.grid.slot d)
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
    rw [(sound.verified.index (target.valid _ m)).2] at choice
    let r := unpack (s &&& (2^28-1))
    have mem (c) (w : c ∈ T) : r.trans p.grid.d c ∈ F.map (encode p.grid.d (r.act B)) := by
      obtain ⟨C,u,e⟩ := List.mem_map.mp w
      rw [← e,← Change.apply_code g]
      exact List.mem_map_of_mem u
    apply all _ choice h (Change.basis g b) len fits
    refine List.cons_subset.mpr ⟨mem _ m,?_⟩
    intro c w
    obtain ⟨e,u,f⟩ := List.mem_map.mp (fixed c w)
    exact f ▸ mem e (sub u)
  contradiction

end Plan
end Beavers.Small.Cover
