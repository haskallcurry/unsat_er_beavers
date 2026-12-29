import Beavers.PrefixSymmetry

/-! A sequence of orbit representatives checks all first resolutions.
Each representative has a list of still possible moves. The search
following that first step is verified separately for each list. -/
namespace Beavers.Certificate.Prefix
abbrev Cases := List (Nat × List Nat)

def pending : Cases → List Nat
  | [] => []
  | (x,moves) :: _ => x :: moves

def plan (N : Nat) (L : List Nat) (perms : List (List Nat)) (before : List Nat) :
    Cases → Bool
  | [] => before.isEmpty
  | (x,moves) :: rest =>
    decide (x < 2^(2*N) ∧ Produces N L x ∧
      (∀ y ∈ before, y ∈ x :: moves) ∧
      ∀ y ∈ before, y ∈ pending rest ∨ ∃ codes ∈ perms,
         let p := Perm.mk N codes
         p.Valid ∧ p.Sends (y :: L) (x :: L)) &&
    plan N L perms (pending rest) rest

variable {N k db W L d backup} {perms : List (List Nat)}

def afterFirst (N db size d : Nat) (backup : List Nat → List Nat → Bool)
    (L : List Nat) (x : Nat) (moves : List Nat) :=
  testWith N db size backup (x :: L) (newMoves N x L moves) (lookup db size x) d

theorem orbits {cases : Cases} (tab : Trusted N db W (k+1)) (back : Covers N k backup)
    (ok : Input N L) (len : L.length = k+1) (nz : W.length ≠ 0)
    (start : ∀ c ∈ L, c < 2^(2*N) ∧ lookup db W.length c = 2^W.length-1)
    (all : plan N L perms (allMoves N L) cases)
    (checks : ∀ z ∈ cases, afterFirst N db W.length d backup L z.1 z.2) :
    Eligible N (k+1) (L.map (decode N)) ∧ ¬ Cheap (L.map (decode N)) (k+1+d+1) := by
  have b : 2^W.length-1 < 2^W.length := by have := Nat.two_pow_pos W.length; omega
  have pos : 2^W.length-1 ≠ 0 := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 0 < W.length by omega)
    rw [Nat.pow_zero] at this; omega
  have inv : Matches N db W.length L (2^W.length-1) := fun c m =>
    ⟨(start c m).1,by rw [(start c m).2]; simp⟩
  have pk := tab.strong b inv pos
  have e := eligible pk len (covers ok) ok.2.1
  rw [len] at e
  have good : Good N L := by
    rintro c m ⟨i,p,q⟩
    exact Bool.noConfusion (q.2.symm.trans (ok.1 c m i (List.mem_range.mpr p.1) p.2))
  refine ⟨e,?_⟩
  intro small
  obtain ⟨r,a⟩ := first (k := k+1+d) (N := N) (L := L) (cannot pk) (by omega) small
  rw [show k+1+d = k+d+1 by omega] at a
  suffices last : ∀ before, Ready N L before (k+d+1) → plan N L perms before cases → False from
    last _ (fun _ t => all_moves good t.1) all
  clear all
  induction cases with
  | nil =>
    intro before ready z
    have := ready r a
    simp [plan] at z
    simp [z] at this
  | cons z rest ih =>
    obtain ⟨x,moves⟩ := z
    intro before ready f
    rw [plan,Bool.and_eq_true,decide_eq_true_eq] at f
    obtain ⟨⟨lt,move,sub,rep⟩,next⟩ := f
    apply ih (fun z m => checks _ (List.mem_cons_of_mem _ m)) _ _ next
    apply advance (perms := perms) (fun c m => (start c m).1) good ready sub rep move
    intro g t
    let mask := lookup db W.length x
    have bound : mask < 2^W.length := Nat.mod_lt _ (Nat.two_pow_pos _)
    have info : Matches N db W.length (x :: L) mask := by
      intro c m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨lt,fun _ e => e⟩
      refine ⟨(start c m).1,?_⟩
      rw [(start c m).2]
      intro i p
      have le : i < W.length := by
        apply Nat.lt_of_not_ge
        intro this
        have z := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide : 0 < 2) this))
        simp [p] at z
      simp [Nat.testBit_two_pow_sub_one,le]
    rw [show k+d+1 = k+1+d by omega]
    exact soundWith tab back g t bound info (checks _ List.mem_cons_self)

end Beavers.Certificate.Prefix
