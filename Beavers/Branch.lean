import Beavers.Eliminate

/-! A recurrence with separate cases for singular variables, short clauses,
high incidence, and inputs with exactly two occurrences of every literal.
Here p and q are known bounds with one and two fewer variables. -/
namespace Beavers.Small
open Classical

theorem thin_bound {F A L l H m k} (s : Problem F A L) (sub : F ⊆ H)
    (live : ∀ C ∈ F, Live A C) (a : l.1 ∈ L) (hit : Occurs F l)
    (thin : ¬ Repeated F (flip l)) (len : F.length ≤ m+1) (ih : Solves (L.length-1) m k) :
    Prove H A (k + freq F l) := by
  by_cases o : Occurs F (flip l)
  · obtain ⟨D,d,t⟩ := o
    exact bounded_elim s sub a d t (fun h => (live D d).opposite h t) thin len ih
  · have u := s.pure (b := l.2) a (fun D d h => o ⟨D,d,h⟩)
    have := occurs_iff.mp hit
    have := freq_add F l
    exact (ih u (List.Subset.trans drop_sub sub) (List.length_erase_of_mem a)
      (by change (dropLit F l).length ≤ _; omega)).mono (by omega)

def Full (F : CNF) (L : List Nat) := ∀ l : Lit, l.1 ∈ L → 2 ≤ freq F l

theorem Full.drop {F L} (t : Full F L) {l : Lit} (a : l.1 ∈ L) :
    (dropLit F l).length + 2 ≤ F.length := by
  have := t l a
  have := freq_add F l
  omega

/-- In a binary clause, setting either literal true removes at least
two clauses. The other branch has a unit, which removes one more. -/
theorem full_binary {F A L C H m k j} (s : Problem F A L) (sub : F ⊆ H)
    (t : Full F L) (c : C ∈ F) (live : Live A C) (w : (vars C L).length ≤ 2)
    (len : F.length ≤ m) (ih : Solves (L.length-1) (m-2) k)
    (ih' : Solves (L.length-2) (m-3) j) : Prove H A (k+j+2) := by
  by_cases z : vars C L = []
  · exact short_leaf s sub c z
  obtain ⟨i,u⟩ := List.exists_mem_of_ne_nil _ z
  have lt := shrink_vars u s.nd
  obtain ⟨a,p⟩ := mem_vars.mp u
  obtain ⟨v,_,bad⟩ := live
  have ne : ¬ C (i,v i) := fun r => bad ⟨_,r,rfl⟩
  have d := t.drop (l := (i,!v i)) a
  have e := t.drop (l := (i,v i)) a
  have el := List.length_erase_of_mem a
  have q := ih (s.step a (!v i)) (List.Subset.trans drop_sub sub) el (by omega)
  have x : C ∈ dropLit F (i,v i) := in_drop.mpr ⟨c,ne⟩
  have p := unit_bound (m := m-2) (k := j) (s.step a (v i)) (List.Subset.trans drop_sub sub)
    x v bad (by omega) (by omega) (by rw [el]; exact ih')
  cases e : v i <;> rw [e] at p q
  · exact (p.split q).mono (by omega)
  · exact (q.split p).mono (by omega)

theorem regular_bound {F A L H m k} (s : Problem F A L) (sub : F ⊆ H)
    (live : ∀ C ∈ F, Live A C) (t : Full F L) (unit : ¬ HasUnit F A)
    (lo : ∀ i ∈ L, 2*m ≤ branches F i + 4)
    (len : F.length ≤ m) (dim : 0 < L.length)
    (ih : Solves (L.length-2) (m-3) k) : Prove H A (2*k+5) := by
  have twice (l : Lit) (a : l.1 ∈ L) : freq F l = 2 := by
    obtain ⟨i,b⟩ := l
    have x := t (i,true) a
    have y := t (i,false) a
    have := freq_add F (i,true)
    have := freq_add F (i,false)
    have p := lo i a
    unfold branches at p
    cases b <;> omega
  have reg : Regular F A := by
    rintro l f ⟨C,c,p⟩
    have a := (s.scope C c l p).resolve_left f.1
    exact ⟨twice l a,twice (flip l) a⟩
  have branch (l : Lit) (a : l.1 ∈ L) : Prove H (add (flip l) A) (k+2) := by
    have f : Free A l := ⟨s.free _ a _,s.free _ a _⟩
    have hit := occurs_iff.mpr (Nat.lt_of_lt_of_le (by decide : 0 < 2) (t l a))
    obtain ⟨j,jf,p,q,b⟩ := reg.child unit live f hit
    have z := s.set a
    have jm : j.1 ∈ L.erase l.1 := by
      obtain ⟨C,c,r⟩ := p
      exact (z.scope C c j r).resolve_left jf.1
    have := t.drop (l := l) a
    exact (thin_bound (m := m-3) (k := k) z (List.Subset.trans drop_sub sub)
      (fun C c => (live C (drop_sub c)).branch f (in_drop.mp c).2) jm p q
      (by omega) (by rw [List.length_erase_of_mem a]; exact ih)).mono (by omega)
  obtain ⟨i,a⟩ := List.exists_mem_of_length_pos dim
  exact ((branch (i,false) a).split (branch (i,true) a)).mono (by omega)

def Step (n m k : Nat) (p q : Nat → Nat) : Prop :=
  3 ≤ n ∧ 4 ≤ m ∧ p m ≤ k ∧
  (∀ r ∈ List.range (m+1), p (m-1) + min r (p (m-r)+1) ≤ k) ∧
  p (m-2) + q (m-3) + 2 ≤ k ∧
  (3*m ≤ 4*n → 2*q (m-3)+5 ≤ k) ∧
  ∀ i ∈ List.range (m-1), ∀ j ∈ List.range (m-1),
    (i+j)*n + 3*m ≤ 2*n*m → i+j+5 ≤ 2*m → p i + p j + 1 ≤ k

instance (n m k p q) : Decidable (Step n m k p q) := by unfold Step; infer_instance

theorem Step.solve {n m k p q} (cert : Step n m k p q)
    (ih : ∀ i, Solves (n-1) i (p i)) (ih' : ∀ i, Solves (n-2) i (q i)) :
    Solves n m k := by
  obtain ⟨hn,hm,pureCost,thinCost,binCost,regCost,wideCost⟩ := cert
  intro F A L H state sub e length
  obtain ⟨G,g,le,z,live⟩ := state.toState.prune
  have gh := List.Subset.trans g sub
  have len : G.length ≤ m := Nat.le_trans le length
  have s : Problem G A L := ⟨z,state.nd,state.free,fun C c => state.scope C (g c)⟩
  apply byContradiction
  intro hard
  have occ (l : Lit) (a : l.1 ∈ L) : Occurs G l := by
    apply byContradiction
    intro no
    have u := s.pure (b := !l.2) a (by
      intro D d h; rw [Bool.not_not] at h; exact no ⟨D,d,h⟩)
    exact hard ((ih m u (List.Subset.trans drop_sub gh)
      (by rw [List.length_erase_of_mem a,e]) (Nat.le_trans (List.length_filter_le ..) len)).mono
      pureCost)
  have both (l : Lit) (a : l.1 ∈ L) : 2 ≤ freq G (flip l) := by
    apply Nat.le_of_not_gt
    intro few
    have hit := occ l a
    have i := freq_add G l
    have t := thinCost (freq G l) (List.mem_range.mpr (by omega))
    by_cases small : freq G l ≤ p (m-freq G l)+1
    · rw [Nat.min_eq_left small] at t
      have j := thin_bound (m := m-1) (k := p (m-1)) s gh live a hit
        (fun r => Nat.not_lt_of_ge r.two few) (by omega) (by rw [e]; exact ih _)
      exact hard (j.mono t)
    rw [Nat.min_eq_right (by omega)] at t
    have := occurs_iff.mp (occ (flip l) a)
    have := freq_add G (flip l)
    exact hard (split
      (ih (m-1) (s.unset a) (List.Subset.trans drop_sub gh)
        (by rw [List.length_erase_of_mem a,e]) (by omega))
      (ih (m-freq G l) (s.set a) (List.Subset.trans drop_sub gh)
        (by rw [List.length_erase_of_mem a,e]) (by omega)) (by omega))
  have full : Full G L := by
    intro l a
    have t := both (flip l) a
    rwa [flip_flip] at t
  by_cases small : ∃ C ∈ G, (vars C L).length ≤ 2
  · obtain ⟨C,c,w⟩ := small
    exact hard ((full_binary s gh full c (live C c) w len (k := p (m-2)) (j := q (m-3))
      (by rw [e]; exact ih _) (by rw [e]; exact ih' _)).mono binCost)
  have wide (C) (c : C ∈ G) : 3 ≤ (vars C L).length :=
    Nat.lt_of_not_ge (fun w => small ⟨C,c,w⟩)
  have low (i) (a : i ∈ L) (lim : branches G i * n + 3*m ≤ 2*n*m) :
      2*m ≤ branches G i + 4 := by
    apply Nat.le_of_not_gt
    intro big
    have y := full.drop (l := (i,true)) a
    have w := full.drop (l := (i,false)) a
    have r := wideCost (dropLit G (i,true)).length (List.mem_range.mpr (by omega))
      (dropLit G (i,false)).length (List.mem_range.mpr (by omega)) lim
      (by unfold branches at big; omega)
    have solve (b) := ih _ (s.step a b) (List.Subset.trans drop_sub gh)
      (by rw [List.length_erase_of_mem a,e]) (Nat.le_refl _)
    exact hard (((solve false).split (solve true)).mono (by rw [Nat.add_comm (p _)]; exact r))
  obtain ⟨i,a,h⟩ := pivot (L := L) (F := G) (by omega) wide
  rw [e] at h
  have t := Nat.mul_le_mul_right (m-G.length) (show 3 ≤ 2*n by omega)
  rw [Nat.mul_sub,Nat.mul_sub] at t
  have := Nat.mul_le_mul_left (2*n) len
  have b := low i a (by omega)
  have d := Nat.mul_le_mul_right n b
  rw [Nat.add_mul,show 2*m*n = 2*n*m by rw [Nat.mul_assoc,Nat.mul_comm m,← Nat.mul_assoc]] at d
  have lim : 3*m ≤ 4*n := by omega
  have lo (j) (r : j ∈ L) : 2*m ≤ branches G j + 4 := by
    by_cases sm : branches G j + 4 ≤ 2*m
    · apply low j r
      have u := Nat.mul_le_mul_right n sm
      rw [Nat.add_mul,show 2*m*n = 2*n*m by rw [Nat.mul_assoc,Nat.mul_comm m,← Nat.mul_assoc]] at u
      omega
    omega
  have unit : ¬ HasUnit G A := by
    rintro ⟨C,c,v,l,h⟩
    have incl : vars C L ⊆ [l.1] := by
      intro j m
      obtain ⟨a,p⟩ := mem_vars.mp m
      rcases p with p | p
      · have := (h _ p).resolve_right (s.free _ a _)
        simp [← this]
      · have := (h _ p).resolve_right (s.free _ a _)
        simp [← this]
    have nd : (vars C L).Nodup := s.nd.sublist List.filter_sublist
    have t := nd.length_le_of_subset incl
    have := wide C c
    simp at t; omega
  exact hard ((regular_bound s gh live full unit lo len (by omega) (k := q (m-3))
    (by rw [e]; exact ih' _)).mono (regCost lim))

end Beavers.Small
