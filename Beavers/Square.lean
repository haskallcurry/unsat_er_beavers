import Beavers.FiveEdges

namespace Beavers.Near
open Classical

theorem Saves.weaken {F A L x y} (h : Saves F A L x) (le : y ≤ x) : Saves F A L y :=
  ⟨by have := h.1; omega, h.2.mono (by omega)⟩

private theorem combine {F n C D v w i j k l} (b : Bounded F n) (u : Unsat F)
    (c : C ∈ F) (p : ¬ Sat v C) (hi : i < n) (hj : j < n) (ne : i ≠ j)
    (mi : Missing C i) (mj : Missing C j) (d : D ∈ F) (q : ¬ Sat w D)
    (hl : l < n) (ml : Missing D l) (kl : k ≠ l) (r : C (k,w k)) : Four F n := by
  have hk := b k ⟨C,c,w k,r⟩
  have ki : k ≠ i := by rintro rfl; exact mi _ r
  have kj : k ≠ j := by rintro rfl; exact mj _ r
  have neq : v k ≠ w k := fun eq => p ⟨(k,w k),r,eq⟩
  let L := (List.range n).erase k
  have sub : [i,j] ⊆ L := by
    intro x h
    have e : x ≠ k := by simp at h; grind
    exact (List.mem_erase_of_ne e).mpr (List.mem_range.mpr (by simp at h; omega))
  have a : Saves F (add (k,!v k) empty) L 3 :=
    face u (frame_step (Frame.start b v)) c p (S := [i,j]) (by simp [ne]) sub (by simp [mi,mj])
  have t : l ∈ L := (List.mem_erase_of_ne (Ne.symm kl)).mpr (List.mem_range.mpr hl)
  have f : Saves F (add (k,!w k) empty) L 1 :=
    face u (frame_step (Frame.start b w)) d q (S := [l]) (by simp) (by simpa) (by simp [ml])
  rw [opposite neq,Bool.not_not] at f
  exact Saves.split (List.mem_range.mpr hk) a f

theorem square_four {F n} (b : Bounded F n) (u : Unsat F) (l : F.length + 4 < 2^n)
    (h : Square F n) : Four F n := by
  obtain ⟨C,c,v,p,i,hi,j,hj,ne,mi,mj⟩ := h
  by_cases ex : ∃ k < n, k ≠ i ∧ k ≠ j ∧ Missing C k
  · obtain ⟨k,hk,x,y,m⟩ := ex
    have t := face u (Frame.start b v) c p (S := [k,i,j]) (by simp [ne,x,y])
      (by simp [hi,hj,hk]) (by simp [mi,mj,m])
    exact t.weaken (by simp)
  apply byContradiction
  intro no
  let W := (cube n).filter (fun w => decide (Sat w C))
  let V := (cube n).filter (fun w => decide (¬ Sat w C))
  have sum (T : List Assignment) : T.length = (T.filter (fun w => decide (Sat w C))).length +
      (T.filter (fun w => decide (¬ Sat w C))).length := by
    induction T with
    | nil => rfl
    | cons w T ih => by_cases a : Sat w C <;> simp [a] at ih ⊢ <;> omega
  have len : 2^n = W.length + V.length := by simpa only [cube_length] using sum (cube n)
  have small : V.length ≤ 4 := by
    let bits := fun w : Assignment => (w i,w j)
    have nd : (V.map bits).Nodup := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ ((cube_apart n).filter _)
      rintro x y a t ⟨k,hk,d⟩ eq
      obtain ⟨r,s⟩ := Prod.mk.inj eq
      have m := missing (of_decide_eq_true (List.mem_filter.mp a).2 : ¬ Sat x C)
        (of_decide_eq_true (List.mem_filter.mp t).2 : ¬ Sat y C) d
      exact ex ⟨k,hk,by rintro rfl; contradiction,by rintro rfl; contradiction,m⟩
    have sub : V.map bits ⊆ [(true,true),(true,false),(false,true),(false,false)] := by
      rintro ⟨a,t⟩ _
      cases a <;> cases t <;> simp
    simpa using nd.length_le_of_subset sub
  have pk : Packing F W := by
    refine List.Pairwise.imp_of_mem ?_ ((cube_apart n).filter _)
    rintro x y a t ⟨k,hk,d⟩ D e
    apply or_iff_not_imp_left.mpr
    intro f
    apply byContradiction
    intro g
    have m := missing f g d
    obtain ⟨⟨r,z⟩,s,eq⟩ := (of_decide_eq_true (List.mem_filter.mp a).2 : Sat x C)
    obtain ⟨⟨r',z'⟩,s',eq'⟩ := (of_decide_eq_true (List.mem_filter.mp t).2 : Sat y C)
    change x r = z at eq
    change y r' = z' at eq'
    subst z z'
    by_cases rk : r = k
    · by_cases rk' : r' = k
      · subst r r'
        have aa : v k ≠ x k := fun a => p ⟨(k,x k),s,a⟩
        have bb : v k ≠ y k := fun a => p ⟨(k,y k),s',a⟩
        exact d ((opposite aa).trans (opposite bb).symm)
      · exact no (combine b u c p hi hj ne mi mj e g hk m rk' s')
    · exact no (combine b u c p hi hj ne mi mj e f hk m rk s)
  have := pk.size (List.Subset.refl _) u
  omega

theorem four_of_length {F n} (b : Bounded F n) (u : Unsat F) (l : F.length + 4 < 2^n) :
    Prove F empty (2^n-5) := by
  suffices h : Four F n by simpa using h.2
  by_cases sq : Square F n
  · exact square_four b u l sq
  obtain ⟨L,h,t,k⟩ := matching u sq
  have le : 5 ≤ L.length := by omega
  obtain ⟨a,c,d,e,f,T,rfl⟩ : ∃ a c d e f T, L = a :: c :: d :: e :: f :: T := by
    clear h t k
    match L with
    | a :: c :: d :: e :: f :: T => exact ⟨_,_,_,_,_,_,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp at le
  have sub : [a,c,d,e,f].Sublist (a :: c :: d :: e :: f :: T) :=
    List.sublist_append_left [a,c,d,e,f] T
  apply five_edges (a := a) (b := c) (c := d) (d := e) (e := f) u
  constructor
  · intro x m
    have g := t x (sub.subset m)
    exact ⟨g,Frame.start b _,List.mem_range.mpr g.1⟩
  · exact List.Pairwise.imp (by simp [Cut,Separate]) (List.Pairwise.sublist sub h)

end Beavers.Near
