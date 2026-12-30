import Beavers.LocalStrategy

/-! Lift a local strategy through a Boolean substitution. One new query
requires at most d old queries when each substituted function depends
on at most d variables. -/
namespace Beavers.LocalStrategy

variable {F G : CNF} {k d b : Nat} {S T : List Nat} {v : Assignment}

private theorem length (dep : Nat → List Nat) (size : ∀ i, (dep i).length ≤ d) (S : List Nat) :
    (S.flatMap dep).length ≤ S.length * d := by
  induction S with
  | nil => simp
  | cons i S ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (size i)

def encode (s : LocalStrategy F k) (dep : Nat → List Nat) (eval : Assignment → Assignment)
    (size : ∀ i, (dep i).length ≤ d) (budget : b*d ≤ k)
    (same : ∀ i v w, Agrees (dep i) v w → eval v i = eval w i)
    (safe : ∀ (S : List Nat) v, s.good (S.flatMap dep) v → ∀ C ∈ G, (∀ l, C l → l.1 ∈ S) → Sat (eval v) C) :
    LocalStrategy G b where
  good S w := ∃ v, s.good (S.flatMap dep) v ∧ w = eval v
  start := by
    obtain ⟨v,g⟩ := s.start
    exact ⟨_,v,g,rfl⟩
  down := by
    rintro S T w ⟨v,h,rfl⟩ sub
    refine ⟨v,s.down h ?_,rfl⟩
    intro i m
    obtain ⟨j,o,p⟩ := List.mem_flatMap.mp m
    exact List.mem_flatMap.mpr ⟨j,sub o,p⟩
  extend := by
    rintro S w ⟨v,h,rfl⟩ lt i
    have l := Nat.le_trans (length dep size (i::S)) (Nat.le_trans
      (Nat.mul_le_mul_right d (show (i::S).length ≤ b from lt)) budget)
    rw [List.flatMap_cons,List.length_append] at l
    obtain ⟨u,g,a⟩ := s.extend_list h l
    refine ⟨_,⟨u,by rw [List.flatMap_cons]; exact g,rfl⟩,?_⟩
    intro j o
    exact same j v u (fun t m => a _ (List.mem_flatMap.mpr ⟨j,o,m⟩))
  safe := by
    rintro S w ⟨v,h,rfl⟩
    exact safe S v h

end Beavers.LocalStrategy
