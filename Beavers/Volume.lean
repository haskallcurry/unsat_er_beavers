import Beavers.NineUpper

/-! A union bound on the assignment cube. Each additional free variable
doubles its size, and each variable in a clause halves the number of
assignments that the clause can exclude. -/
namespace Beavers.Small
open Classical

noncomputable def volume (F : CNF) (L : List Nat) :=
  (F.map fun C => 2^(L.length - (vars C L).length)).sum

theorem volume_cons (C F L) :
    volume (C :: F) L = 2^(L.length - (vars C L).length) + volume F L := rfl

theorem volume_split (F : CNF) (i : Nat) (L : List Nat) :
    volume (dropLit F (i,true)) L + volume (dropLit F (i,false)) L ≤ volume F (i :: L) := by
  induction F with
  | nil => simp [volume,dropLit]
  | cons C F ih =>
    rw [volume_cons]
    have w : (vars C (i :: L)).length =
        if C (i,true) ∨ C (i,false) then (vars C L).length+1 else (vars C L).length := by
      by_cases h : C (i,true) ∨ C (i,false) <;> simp [vars,h]
    have sm : (vars C L).length ≤ L.length := List.length_filter_le ..
    have step : 2^(L.length+1-(vars C L).length) = 2^(L.length-(vars C L).length)*2 := by
      rw [show L.length+1-(vars C L).length = L.length-(vars C L).length+1 by omega,Nat.pow_succ]
    rw [List.length_cons,w]
    have d (l) : dropLit (C :: F) l =
        if C l then dropLit F l else C :: dropLit F l := by
      by_cases h : C l <;> simp [dropLit,h]
    by_cases p : C (i,true) <;> by_cases q : C (i,false) <;>
      simp only [p,q,d,volume_cons,↓reduceIte,true_or,false_or,Nat.add_sub_add_right] <;> omega

theorem Problem.volume_le {F A L} (s : Problem F A L) : 2^L.length ≤ volume F L := by
  induction L generalizing F A with
  | nil =>
    obtain ⟨C,c⟩ := List.exists_mem_of_length_pos s.toState.pos
    cases F with
    | nil => contradiction
    | cons D F => rw [volume_cons]; simp
  | cons i L ih =>
    have child (b) := s.step (i := i) List.mem_cons_self b
    simp only [List.erase_cons_head] at child
    have := ih (child true)
    have := ih (child false)
    have := volume_split F i L
    rw [List.length_cons,Nat.pow_succ]; omega

/-- After setting a literal, a surviving clause of width at least
three can cover at most one eighth of the smaller cube, or a quarter
if it contains the opposite literal. -/
theorem wide_volume {F L l r} (nd : L.Nodup) (dim : L.length = r+4) (m : l.1 ∈ L)
    (wide : ∀ C ∈ F, 3 ≤ (vars C L).length) :
    volume (dropLit F l) (L.erase l.1) + 2^r * freq F l ≤
      2^r * F.length + 2^r * freq F (flip l) := by
  have pow : 0 < 2^r := Nat.two_pow_pos r
  have dim' : (L.erase l.1).length = r+3 := by rw [List.length_erase_of_mem m,dim]; omega
  induction F with
  | nil => simp [volume,freq,dropLit]
  | cons C F ih =>
    have t := ih (fun D d => wide D (List.mem_cons_of_mem _ d))
    have w := wide C List.mem_cons_self
    by_cases p : C l
    · have e : dropLit (C :: F) l = dropLit F l := by simp [dropLit,p]
      rw [e]
      by_cases q : C (flip l) <;> simp [freq,p,q,Nat.mul_succ] at t ⊢ <;> omega
    have e : dropLit (C :: F) l = C :: dropLit F l := by simp [dropLit,p]
    rw [e,volume_cons,dim']
    by_cases q : C (flip l)
    · have n : l.1 ∈ vars C L := lit_mem (l := flip l) m q
      have := width_drop nd n
      have u : 2^(r+3-(vars C (L.erase l.1)).length) ≤ 2^(r+1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at u
      simp [freq,p,q,Nat.mul_succ] at t ⊢; omega
    have n : l.1 ∉ vars C L := by
      intro a
      have z := (mem_vars.mp a).2
      obtain ⟨i,b⟩ := l
      cases b <;> simp [flip] at p q z <;> grind
    rw [width_keep nd n]
    have : 2^(r+3-(vars C L).length) ≤ 2^r := Nat.pow_le_pow_right (by decide) (by omega)
    simp [freq,p,q,Nat.mul_succ] at t ⊢; omega

end Beavers.Small
