import Beavers.Volume
import Beavers.Reuse

/-! A minimal refutation with one fewer resolution than inputs must
be a tree. On removing its last pivot from the free variables, the
two parents each exclude the entire smaller cube. The total volume
of the inputs on that cube must therefore be at least twice its size. -/
namespace Beavers.Small
open Classical Reuse

private noncomputable def faceSize (L : List Nat) (C : Clause) :=
  2^(L.length - (vars C L).length)

private theorem face_le {L : List Nat} (nd : L.Nodup) {C D : Clause} {l : Lit}
    (sub : ∀ a, C a → a ≠ l → D a) : faceSize L D ≤ 2 * faceSize L C := by
  have t : vars C L ⊆ l.1 :: vars D L := by
    intro i m
    by_cases e : i = l.1
    · exact List.mem_cons.mpr (Or.inl e)
    obtain ⟨a,p⟩ := mem_vars.mp m
    have ne (b : Bool) : (i,b) ≠ l := fun u => e (congrArg Prod.fst u)
    exact List.mem_cons_of_mem _ (mem_vars.mpr ⟨a,p.imp
      (fun x => sub _ x (ne _)) (fun x => sub _ x (ne _))⟩)
  have : (vars C L).length ≤ (l.1 :: vars D L).length :=
    (nd.sublist List.filter_sublist).length_le_of_subset t
  rw [List.length_cons] at this
  unfold faceSize
  rw [Nat.mul_comm,← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem face_sub {L : List Nat} (nd : L.Nodup) :
    Subadditive (faceSize L) := by
  intro C D i
  have x := face_le (C := C) (D := resolve C D i) (l := (i,true)) nd
    (fun _ p n => Or.inl ⟨p,n⟩)
  have y := face_le (C := D) (D := resolve C D i) (l := (i,false)) nd
    (fun _ p n => Or.inr ⟨p,n⟩)
  omega

private theorem face_all {A C : Clause} {i : Nat} {b : Bool} {L : List Nat}
    (free : ∀ j ∈ L, ∀ v, ¬ A (j,v)) (out : i ∉ L)
    (sub : ∀ a, C a → a ≠ (i,b) → A a) : faceSize L C = 2^L.length := by
  have z : vars C L = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j m
    obtain ⟨a,p⟩ := mem_vars.mp m
    have ne : j ≠ i := by rintro rfl; contradiction
    have bad (v : Bool) (x : C (j,v)) := free j a v (sub _ x (by simp [ne]))
    exact p.elim (bad _) (bad _)
  simp [faceSize,z]

private theorem ordinary_models {F G r v} (d : Derive F G r 0) (m : Models v F) :
    Models v G := by
  generalize he : 0 = e at d
  induction d with
  | start => exact m
  | ext => contradiction
  | @res H r _ C D i _ c d _ _ ih =>
    intro E a
    rcases List.mem_cons.mp a with rfl | e
    · exact sat_resolve i (ih he C c) (ih he D d)
    exact ih he _ e

theorem Problem.root_volume {F A L} (s : Problem F A L) (min : Minimal F A)
    (pos : 0 < L.length) (two : 2 ≤ F.length) (p : Prove F A (F.length-1)) :
    ∃ i ∈ L, 2^L.length ≤ volume F (L.erase i) := by
  obtain ⟨G,r,R,t,u,v,le⟩ := p
  generalize he : 0 = e at t
  induction t generalizing R with
  | start =>
    have := min [R] (by simp [u]) ⟨s.valid,fun a bad m => by
      obtain ⟨l,p,q⟩ := m R (by simp)
      exact bad ⟨l,v l p,q⟩⟩
    simp at this
    omega
  | ext => contradiction
  | @res H r e C D i prev c d posC negD ih =>
    subst e
    rcases List.mem_cons.mp u with rfl | a
    · by_cases eq : C = D
      · subst D
        refine ih C c ?_ (by omega) rfl
        intro l p
        by_cases e : l = (i,true)
        · exact v l (Or.inr ⟨p,by simp [e]⟩)
        exact v l (Or.inl ⟨p,e⟩)
      obtain ⟨j,a,n⟩ : ∃ j ∈ L, i ∉ L.erase j := by
        by_cases m : i ∈ L
        · exact ⟨i,m,s.nd.not_mem_erase⟩
        obtain ⟨j,a⟩ := List.exists_mem_of_length_pos pos
        exact ⟨j,a,fun u => m (List.mem_of_mem_erase u)⟩
      obtain ⟨S,nd,sub,tr,J,_,z,w,_⟩ := trace prev [C,D] (by simp [eq]) (by simp [c,d])
      have lo := min S sub ⟨s.valid,fun a bad m => by
        have h := ordinary_models z m
        obtain ⟨l,p,q⟩ := sat_resolve i (h C (w (by simp))) (h D (w (by simp)))
        exact bad ⟨l,v l p,q⟩⟩
      have := tr.bound
      simp only [List.length_cons,List.length_nil] at this
      have sum := Nat.le_trans
        (tr.tight (by simp; omega) _ (face_sub (s.nd.erase j))) (total_sub _ nd sub)
      have free : ∀ k ∈ L.erase j, ∀ b, ¬ A (k,b) :=
        fun k u => s.free k (List.mem_of_mem_erase u)
      have x := face_all (C := C) (b := true) free n (fun l p t => v l (Or.inl ⟨p,t⟩))
      have y := face_all (C := D) (b := false) free n (fun l p t => v l (Or.inr ⟨p,t⟩))
      simp only [cons_total,x,y,show total (faceSize (L.erase j)) [] = 0 from rfl,Nat.add_zero] at sum
      refine ⟨j,a,?_⟩
      rw [show L.length = (L.erase j).length+1 by rw [List.length_erase_of_mem a]; omega,
        Nat.pow_succ,Nat.mul_two]
      exact sum
    exact ih R a v (by omega) rfl

end Beavers.Small
