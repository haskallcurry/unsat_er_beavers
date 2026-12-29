import Beavers.Prune

namespace Beavers.Near

variable {F : CNF} {n i j : Nat} {a b c d e : Edge}

def Family (F : CNF) (n : Nat) (E : List Edge) :=
  (∀ a ∈ E, Ready F n empty (List.range n) a) ∧ E.Pairwise (Cut (List.range n))

def Across (n i : Nat) (a b : Edge) :=
  i < n ∧ i ≠ a.dir ∧ i ≠ b.dir ∧ a.x i ≠ b.x i

theorem Across.symm (p : Across n i a b) : Across n i b a :=
  ⟨p.1,p.2.2.1,p.2.1,Ne.symm p.2.2.2⟩

theorem across_exists (p : Cut (List.range n) a b) : ∃ i, Across n i a b := by
  simpa [Cut,Across] using p

local macro "unpack" : tactic => `(tactic|
  simp only [Family,List.pairwise_cons,List.forall_mem_cons,List.Pairwise.nil,List.not_mem_nil,
    false_implies,implies_true,and_true] at *)

local macro "reorder" : tactic => `(tactic| (unpack; grind [→ Cut.symm]))

abbrev Four (F : CNF) (n : Nat) := Saves F empty (List.range n) 4

private theorem parallel (u : Unsat F) (h : Family F n [a,b,c,d])
    (p : Across n i a b) (q : Across n i c d) (eq : a.x i = c.x i) : Four F n := by
  unpack
  obtain ⟨⟨ra,rb,rc,rd⟩,⟨_,ac,_⟩,⟨_,bd⟩,_⟩ := h
  obtain ⟨hi,x,y,ne⟩ := p
  obtain ⟨_,z,w,nd⟩ := q
  have eb := opposite ne
  have ed := (opposite nd).trans (congrArg (!·) eq.symm)
  have f := (ra.step x rfl).two (rc.step z eq.symm) u (ac.step eq)
  have g := (rb.step y eb).two (rd.step w ed) u (bd.step (eb.trans ed.symm))
  rw [Bool.not_not] at g
  exact Saves.split (List.mem_range.mpr hi) f g

private theorem dual (u : Unsat F) (h : Family F n [a,b,c,d])
    (p : Across n i a b) (q : Across n i c d) : Four F n := by
  by_cases eq : a.x i = c.x i
  · exact parallel u h p q eq
  · exact parallel u (a := a) (b := b) (c := d) (d := c) (by reorder) p q.symm
      (by have := q.2.2.2; cases t : c.x i <;> simp [t] at * <;> grind)

private theorem side (u : Unsat F) (h : Family F n [a,b,c,d,e]) (p : Across n i a b)
    (x : i ≠ c.dir) (y : i ≠ d.dir) (z : i ≠ e.dir)
    (r : c.x i = a.x i) (s : d.x i = a.x i) (t : e.x i = a.x i) : Four F n := by
  unpack
  obtain ⟨⟨ra,rb,rc,rd,re⟩,⟨_,ac,ad,ae⟩,_,⟨cd,ce⟩,de⟩ := h
  obtain ⟨hi,m,k,ne⟩ := p
  have f := four_edges u (ra.step m rfl) (rc.step x r) (rd.step y s) (re.step z t)
    (ac.step r.symm) (ad.step s.symm) (ae.step t.symm)
    (cd.step (r.trans s.symm)) (ce.step (r.trans t.symm)) (de.step (s.trans t.symm))
  have g := (rb.step k (opposite ne)).one u
  rw [Bool.not_not] at g
  exact Saves.split (List.mem_range.mpr hi) f g

private theorem intact (u : Unsat F) (h : Family F n [a,b,c,d,e]) (p : Across n i a b)
    (x : i ≠ c.dir) (y : i ≠ d.dir) (z : i ≠ e.dir) : Four F n := by
  by_cases cd : c.x i = d.x i
  · by_cases ce : c.x i = e.x i
    · by_cases ca : c.x i = a.x i
      · exact side u h p x y z ca (cd.symm.trans ca) (ce.symm.trans ca)
      · have cb : c.x i = b.x i := by
          have := p.2.2.2
          cases t : a.x i <;> simp [t] at ca this <;> grind
        exact side u (c := c) (d := d) (e := e) (by reorder) p.symm x y z cb
          (cd.symm.trans cb) (ce.symm.trans cb)
    · exact dual u (c := c) (d := e) (by reorder) p ⟨p.1,x,z,ce⟩
  · exact dual u (c := c) (d := d) (by reorder) p ⟨p.1,x,y,cd⟩

/-- If the split separates one edge from three, the only obstruction
inside the triple is that each cut destroys the remaining edge. -/
private theorem blocked (u : Unsat F) (no : ¬ Four F n)
    (h : Family F n [a,b,c,d]) (p : Across n i a b)
    (x : i ≠ c.dir) (y : i ≠ d.dir)
    (r : c.x i = a.x i) (s : d.x i = a.x i) :
    Across n d.dir a c := by
  unpack
  obtain ⟨⟨ra,rb,rc,rd⟩,⟨_,ac,ad⟩,_,cd⟩ := h
  obtain ⟨j,m,k,l,t⟩ := ac.step r.symm
  by_cases z : j = d.dir
  · subst j
    exact ⟨List.mem_range.mp (List.mem_of_mem_erase m),k,l,t⟩
  have f := cut3 (ra.step p.2.1 rfl) (rc.step x r) (rd.step y s) u m k l z t
    (ad.step s.symm) (cd.step (r.trans s.symm))
  have g := (rb.step p.2.2.1 (opposite p.2.2.2)).one u
  rw [Bool.not_not] at g
  exact False.elim (no (Saves.split (List.mem_range.mpr p.1) f g))

private theorem triple (u : Unsat F) (h : Family F n [a,b,c,d,e]) (p : Across n i a b)
    (x : i ≠ c.dir) (y : i ≠ d.dir)
    (r : c.x i = a.x i) (s : d.x i = a.x i) : Four F n := by
  apply Classical.byContradiction
  intro no
  have be : Cut (List.range n) b e := by reorder
  obtain ⟨j,q⟩ := across_exists be
  by_cases jd : j = d.dir
  · subst j
    exact no (dual u (by reorder) q (blocked u no (by reorder) p x y r s))
  by_cases jc : j = c.dir
  · subst j
    exact no (dual u (by reorder) q (blocked u no (by reorder) p y x s r))
  by_cases ja : j = a.dir
  · subst j
    have t : Across n i c b := ⟨p.1,x,p.2.2.1,by rw [r]; exact p.2.2.2⟩
    exact no (dual u (by reorder) q (blocked u no (by reorder) t y p.2.1 (s.trans r.symm) r.symm))
  exact no (intact u (by reorder) q ja jc jd)

private theorem survivors (u : Unsat F) (h : Family F n [a,b,c,d,e])
    (p : Across n i a b) (x : i ≠ c.dir) (y : i ≠ d.dir) : Four F n := by
  by_cases cd : c.x i = d.x i
  · by_cases ca : c.x i = a.x i
    · exact triple u h p x y ca (cd.symm.trans ca)
    · have cb : c.x i = b.x i := by
        have := p.2.2.2
        cases t : a.x i <;> simp [t] at ca this <;> grind
      exact triple u (e := e) (by reorder) p.symm x y cb (cd.symm.trans cb)
  · exact dual u (c := c) (d := d) (by reorder) p ⟨p.1,x,y,cd⟩

private theorem lost (u : Unsat F) (no : ¬ Four F n) (h : Family F n [a,b,c,d,e])
    (p : Across n i a b) :
    (i = c.dir ∧ i = d.dir) ∨ (i = c.dir ∧ i = e.dir) ∨ (i = d.dir ∧ i = e.dir) := by
  have x := fun z w => no (survivors u h p z w)
  have y := fun z w => no (survivors u (c := c) (d := e) (e := d) (by reorder) p z w)
  have t := fun z w => no (survivors u (c := d) (d := e) (e := c) (by reorder) p z w)
  grind

private theorem collision (u : Unsat F) (no : ¬ Four F n) (h : Family F n [a,b,c,d,e])
    (_p : Across n i a b) (x : i = c.dir) (y : i = d.dir) : False := by
  obtain ⟨j,q⟩ := across_exists (a := c) (b := d) (n := n) (by reorder)
  have t := lost u no (c := a) (d := b) (e := e) (by reorder) q
  have aux {a b c d e : Edge} (g : Family F n [a,b,c,d,e])
      (hd : a.dir = b.dir) (hk : c.dir = d.dir) : False := by
    obtain ⟨k,s⟩ := across_exists (a := a) (b := c) (n := n) (by reorder)
    exact no (survivors u (c := b) (d := d) (e := e) (by reorder) s
      (by rw [← hd]; exact s.2.1) (by rw [← hk]; exact s.2.2.1))
  rcases t with ⟨f,g⟩ | ⟨f,g⟩ | ⟨f,g⟩
  · exact aux (a := c) (b := d) (c := a) (d := b) (e := e) (by clear aux; reorder) (x.symm.trans y) (f.symm.trans g)
  · exact aux (a := c) (b := d) (c := a) (d := e) (e := b) (by clear aux; reorder) (x.symm.trans y) (f.symm.trans g)
  · exact aux (a := c) (b := d) (c := b) (d := e) (e := a) (by clear aux; reorder) (x.symm.trans y) (f.symm.trans g)

theorem five_edges (u : Unsat F) (h : Family F n [a,b,c,d,e]) : Four F n := by
  apply Classical.byContradiction
  intro no
  obtain ⟨i,p⟩ := across_exists (a := a) (b := b) (n := n) (by reorder)
  rcases lost u no h p with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
  · exact collision u no h p x y
  · exact collision u no (e := d) (by reorder) p x y
  · exact collision u no (e := c) (by reorder) p x y

end Beavers.Near
