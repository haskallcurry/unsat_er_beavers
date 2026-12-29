import Beavers.Matching

namespace Beavers.Near

/-- A proof saving at least s internal nodes of a complete decision tree. -/
def Saves (F : CNF) (A : Clause) (L : List Nat) (s : Nat) :=
  s+1 ≤ 2^L.length ∧ Prove F A (2^L.length-(s+1))

theorem Saves.split {F A L s t i b} (hi : i ∈ L)
    (p : Saves F (add (i,!b) A) (L.erase i) s)
    (q : Saves F (add (i,b) A) (L.erase i) t) : Saves F A L (s+t) := by
  obtain ⟨a,p⟩ := p
  obtain ⟨d,q⟩ := q
  have := power hi
  refine ⟨by omega,?_⟩
  cases b
  · exact (p.split q).mono (by omega)
  · exact (q.split p).mono (by omega)

theorem frame_step {F A L v i} (h : Frame F A L v) :
    Frame F (add (i,!v i) A) (L.erase i) v := by
  have e : setVar v i (!(!v i)) = v := by
    funext k
    by_cases eq : k = i <;> simp [setVar,eq]
  simpa only [e] using (h.pick (i := i)).step (!v i)

theorem face {F A L v C} (u : Unsat F) (h : Frame F A L v) (c : C ∈ F)
    (bad : ¬ Sat v C) {S : List Nat} (nd : S.Nodup) (sub : S ⊆ L)
    (m : ∀ i ∈ S, Missing C i) : Saves F A L (2^S.length-1) := by
  induction L using (measure (fun L : List Nat => L.length)).wf.induction generalizing A with
  | h L ih =>
    by_cases ex : ∃ i ∈ L, i ∉ S
    · obtain ⟨i,a,ne⟩ := ex
      have z : S ⊆ L.erase i := by
        intro j b
        exact (List.mem_erase_of_ne (by rintro rfl; contradiction)).mpr (sub b)
      have lt : (L.erase i).length < L.length := by
        have := List.length_pos_of_mem a
        rw [List.length_erase_of_mem a]; omega
      have p := ih _ lt (frame_step h) z
      have q : Saves F (add (i,v i) A) (L.erase i) 0 :=
        ⟨Nat.pow_pos (by decide),tree u ((h.pick (i := i)).step (v i))⟩
      exact Saves.split a p q
    · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (nd.length_le_of_subset sub)
      refine ⟨by have : 0 < 2^S.length := Nat.pow_pos (by decide); omega,Prove.leaf c ?_⟩
      rintro ⟨i,b⟩ p
      have n : i ∉ S := fun a => m i a b p
      exact h i (fun a => ex ⟨i,a,n⟩) ⟨C,c,b,p⟩ b (fun eq => bad ⟨(i,b),p,eq⟩)

theorem square_save {F n} (b : Bounded F n) (u : Unsat F) (h : Square F n) :
    Saves F empty (List.range n) 3 := by
  obtain ⟨C,c,v,d,i,hi,j,hj,ne,p,q⟩ := h
  exact face u (Frame.start b v) c d (S := [i,j]) (by simp [ne])
    (by simp [hi,hj]) (by simp [p,q])

def Ready (F : CNF) (n : Nat) (A : Clause) (L : List Nat) (e : Edge) :=
  Edge.good F n e ∧ Frame F A L e.x ∧ e.dir ∈ L

def Cut (L : List Nat) (e f : Edge) :=
  ∃ i ∈ L, i ≠ e.dir ∧ i ≠ f.dir ∧ e.x i ≠ f.x i

theorem Cut.symm {L e f} (h : Cut L e f) : Cut L f e := by
  obtain ⟨i,a,b,c,d⟩ := h
  exact ⟨i,a,c,b,Ne.symm d⟩

theorem Cut.step {L e f i} (h : Cut L e f) (eq : e.x i = f.x i) : Cut (L.erase i) e f := by
  obtain ⟨j,a,b,c,d⟩ := h
  exact ⟨j,(List.mem_erase_of_ne (by rintro rfl; contradiction)).mpr a,b,c,d⟩

theorem Ready.step {F n A L e i b} (h : Ready F n A L e) (ne : i ≠ e.dir) (a : e.x i = b) :
    Ready F n (add (i,!b) A) (L.erase i) e := by
  subst b
  exact ⟨h.1,frame_step h.2.1,(List.mem_erase_of_ne (Ne.symm ne)).mpr h.2.2⟩

theorem Ready.one {F n A L e} (h : Ready F n A L e) (u : Unsat F) : Saves F A L 1 := by
  obtain ⟨⟨_,_,_,C,c,d,miss⟩,r,m⟩ := h
  exact ⟨Nat.pow_le_pow_right (by decide : 0 < 2) (List.length_pos_of_mem m),save u r c d miss m⟩

private theorem opposite {x y : Bool} (ne : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all

theorem Ready.two {F n A L e f} (h : Ready F n A L e) (g : Ready F n A L f)
    (u : Unsat F) (d : Cut L e f) : Saves F A L 2 := by
  obtain ⟨i,m,a,b,c⟩ := d
  have p := (h.step a rfl).one u
  have q := (g.step b (opposite c)).one u
  rw [Bool.not_not] at q
  exact Saves.split m p q

private theorem cut3 {F n A L e f g i} (a : Ready F n A L e) (b : Ready F n A L f)
    (c : Ready F n A L g) (u : Unsat F) (m : i ∈ L) (x : i ≠ e.dir) (y : i ≠ f.dir)
    (z : i ≠ g.dir) (ne : e.x i ≠ f.x i) (eg : Cut L e g) (fg : Cut L f g) :
    Saves F A L 3 := by
  have p := a.step x rfl
  have q := b.step y (opposite ne)
  rw [Bool.not_not] at q
  by_cases eq : g.x i = e.x i
  · have r := c.step z eq
    exact Saves.split m (p.two r u (eg.step eq.symm)) (q.one u)
  · have j := opposite (Ne.symm eq)
    have r := c.step z j
    rw [Bool.not_not] at r
    exact Saves.split m (p.one u) (q.two r u (fg.step ((opposite ne).trans j.symm)))

theorem four_edges {F n A L e f g h} (u : Unsat F) (a : Ready F n A L e)
    (b : Ready F n A L f) (c : Ready F n A L g) (d : Ready F n A L h)
    (ef : Cut L e f) (eg : Cut L e g) (eh : Cut L e h)
    (fg : Cut L f g) (fh : Cut L f h) (gh : Cut L g h) :
    Saves F A L 3 := by
  obtain ⟨i,m,x,y,ne⟩ := ef
  by_cases ig : i = g.dir
  · by_cases ih : i = h.dir
    · obtain ⟨j,t,z,w,nj⟩ := gh
      by_cases je : j = e.dir
      · obtain ⟨k,s,r,p,nk⟩ := eg
        have kh : k ≠ h.dir := by rw [← ih,ig]; exact p
        exact cut3 a c d u s r p kh nk eh ⟨j,t,z,w,nj⟩
      · exact cut3 c d a u t z w je nj eg.symm eh.symm
    · exact cut3 a b d u m x y ih ne eh fh
  · exact cut3 a b c u m x y ig ne eg fg

theorem three_of_length {F n} (b : Bounded F n) (u : Unsat F) (l : F.length + 3 < 2^n) :
    Refutes F (2^n-4) := by
  suffices h : Saves F empty (List.range n) 3 by simpa using h.2.finish
  by_cases sq : Square F n
  · exact square_save b u sq
  obtain ⟨L,h,t,k⟩ := matching u sq
  have le : 4 ≤ L.length := by omega
  obtain ⟨e,f,g,j,T,rfl⟩ : ∃ e f g j T, L = e :: f :: g :: j :: T := by
    clear h t k
    match L with
    | e :: f :: g :: j :: T => exact ⟨_,_,_,_,_,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] => simp at le
  have r (x) (a : x ∈ e :: f :: g :: j :: T) : Ready F n empty (List.range n) x :=
    ⟨t x a,Frame.start b _,List.mem_range.mpr (t x a).1⟩
  have cut {x y} (s : Separate n x y) : Cut (List.range n) x y := by simpa [Cut,Separate] using s
  simp only [List.pairwise_cons,List.forall_mem_cons] at h
  exact four_edges u (r e (by simp)) (r f (by simp)) (r g (by simp)) (r j (by simp))
    (cut h.1.1) (cut h.1.2.1) (cut h.1.2.2.1) (cut h.2.1.1) (cut h.2.1.2.1) (cut h.2.2.1.1)

end Beavers.Near
