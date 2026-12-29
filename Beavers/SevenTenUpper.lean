import Beavers.ThreeSplit
import Beavers.SixNineUpper

/-! Deficiency three on seven and eight variables. -/
namespace Beavers.Small
open Classical

namespace ThreeSplit
variable {F A L l} (h : Instance F A L)
include h

theorem balanced (a : l.1 ∈ L) (lo : 3 ≤ freq F l) (hi : 3 ≤ freq F (flip l)) :
    Prove F A (2*max (L.length-1) (2*L.length-7) + 1) := by
  have t := frequent h (l := flip l) a hi
  rw [flip_flip] at t
  exact split t (frequent h a lo) (by omega)

theorem low (dim : L.length ≤ 8) (hard : ¬ Prove F A (3*L.length-4)) :
    ∀ j : Lit, j.1 ∈ L → 3 ≤ freq F j → freq F (flip j) ≤ 2 := by
  intro j a t
  have := h.dim
  exact Nat.le_of_not_gt fun big => hard ((balanced h a t big).mono (by omega))

theorem regular (dim : L.length ≤ 8) (hard : ¬ Prove F A (3*L.length-4)) :
    ∀ j : Lit, j.1 ∈ L → freq F j = 2 := by
  intro j a
  obtain ⟨k,b,top⟩ := Core.some_max (F := F) a
  have x := top j a
  have y := top (flip j) a
  have z := h.high j.1 a
  rw [degree_eq F j] at z
  by_cases big : 3 ≤ freq F k
  · exact False.elim (hard ((split_top h b big top (low h dim hard)).mono (by omega)))
  omega

end ThreeSplit

/-- Either a unit or a variable of degree at most three reduces both
dimensions by one for at most two steps. -/
theorem Core.high_three {F A L r} (s : Core F A L) (sat : Saturated F A L)
    (dim : 5 ≤ L.length) (len : F.length = L.length+3)
    (ih : CoreCost (L.length-1) (F.length-1) r) (hard : ¬ Prove F A (r+2)) :
    ThreeSplit.Instance F A L := by
  have no : ¬ HasUnit F A := fun u => hard ((CoreStep.unit s u rfl rfl ih).mono (by omega))
  refine ⟨s,sat,no,dim,len,?_⟩
  intro i a
  apply Nat.le_of_not_gt
  intro bad
  have := occurs_iff.mp (s.occurs (l := (i,true)) a)
  have := occurs_iff.mp (s.occurs (l := (i,false)) a)
  unfold degree at bad
  obtain ⟨l,m,one,two⟩ : ∃ l : Lit, l.1 ∈ L ∧ freq F (flip l) = 1 ∧ freq F l ≤ 2 := by
    by_cases x : freq F (i,true) = 1
    · exact ⟨(i,false),a,x,by omega⟩
    exact ⟨(i,true),a,by change freq F (i,false) = 1; omega,by omega⟩
  exact hard ((s.elim_cost (k := r) m one
    (fun _ z e => ih z (List.length_erase_of_mem m) (by omega))).mono (by omega))

private theorem step {F A L} (s : Core F A L) (dim : 7 ≤ L.length ∧ L.length ≤ 8)
    (len : F.length = L.length+3) (ih : CoreCost (L.length-1) (F.length-1) (3*L.length-7)) :
    Prove F A (3*L.length-4) := by
  obtain ⟨G,g,sat,e,w⟩ := s.saturate
  apply w.prove
  rw [← e] at ih
  apply byContradiction
  intro hard
  have h := g.high_three sat (by omega) (by omega) ih (fun cheap => hard (cheap.mono (by omega)))
  have two := ThreeSplit.regular h dim.2 hard
  have full : Full G L := fun l m => Nat.le_of_eq (two l m).symm
  obtain ⟨C,c,k⟩ : ∃ C ∈ G, (vars C L).length ≤ 2 := by
    apply byContradiction
    intro no
    have d := Eight.wide_sum (F := G) (L := L) (fun C c => Nat.lt_of_not_ge (fun u => no ⟨C,c,u⟩))
    have u := Eight.sum_bound (f := degree G) (L := L) (m := 4)
      (fun i a => Nat.add_le_add (Nat.le_of_eq (two (i,true) a)) (Nat.le_of_eq (two (i,false) a)))
    omega
  have := g.width h.no c
  obtain ⟨i,m⟩ := List.exists_mem_of_length_pos (show 0 < (vars C L).length by omega)
  obtain ⟨a,u⟩ := mem_vars.mp m
  obtain ⟨v,p⟩ : ∃ v, C (i,v) := u.elim (fun t => ⟨true,t⟩) (fun t => ⟨false,t⟩)
  obtain ⟨j,b,ne,q,sub⟩ := g.binary_other (l := (i,v)) h.no a c p k
  have bin : Nine.Binary G A L C (i,v) j := ⟨c,a,b,ne,p,q,sub,k⟩
  have z := bin.eliminate (r := 3*L.length-7) g sat full (two _ b) (by
    intro T t high low
    have d : (L.erase j.1).length = L.length-1 := List.length_erase_of_mem b
    by_cases eq : T.length = G.length-1
    · exact ih t d eq
    exact (t.two (by omega)).mono (by omega))
  rw [two j b] at z
  exact hard (z.mono (by omega))

theorem seven_ten_seventeen : CoreCost 7 10 17 := by
  intro F A L s dim len
  have t := step s (by omega) (by omega) (by
    rw [dim,len]
    exact fun g a b => (six_nine_thirteen g a b).mono (by decide))
  rwa [dim] at t

theorem eight_eleven_twenty : CoreCost 8 11 20 := by
  intro F A L s dim len
  have t := step s (by omega) (by omega) (by rw [dim,len]; exact seven_ten_seventeen)
  rwa [dim] at t

end Beavers.Small
