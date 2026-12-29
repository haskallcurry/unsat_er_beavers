import Beavers.Core

namespace Beavers

def add (l : Lit) (A : Clause) : Clause := fun a => a = l ∨ A a

/-- Derive some subclause of A by ordinary resolution in at most k steps. -/
def Prove (F : CNF) (A : Clause) (k : Nat) :=
  ∃ G r C, Derive F G r 0 ∧ C ∈ G ∧ (∀ l, C l → A l) ∧ r ≤ k

theorem Prove.leaf {F : CNF} {A C : Clause} {k} (c : C ∈ F)
    (h : ∀ l, C l → A l) : Prove F A k :=
  ⟨F,0,C,.start,c,h,Nat.zero_le _⟩

theorem Derive.weaken {F G r} (d : Derive F G r 0) {H : CNF} (s : F ⊆ H) :
    ∃ J, Derive H J r 0 ∧ G ⊆ J := by
  generalize he : 0 = e at d
  induction d with
  | start => exact ⟨H,.start,s⟩
  | res _ c a p q ih =>
    obtain ⟨J,d,t⟩ := ih he
    exact ⟨_,d.res (t c) (t a) p q,List.cons_subset_cons _ t⟩
  | ext => contradiction

theorem Prove.split {F A i k j}
    (p : Prove F (add (i,true) A) k) (q : Prove F (add (i,false) A) j) :
    Prove F A (k+j+1) := by
  obtain ⟨G,r,C,d,c,a,h⟩ := p
  obtain ⟨H,s,D,e,b,t,u⟩ := q
  by_cases pc : C (i,true)
  · by_cases pd : D (i,false)
    · obtain ⟨J,f,v⟩ := e.weaken d.subset
      refine ⟨_,_,resolve C D i,(d.trans f).res (f.subset c) (v b) pc pd,by simp,?_,by omega⟩
      rintro l (⟨hc,ne⟩ | ⟨hd,ne⟩)
      · exact (a l hc).resolve_left ne
      · exact (t l hd).resolve_left ne
    · exact ⟨H,s,D,e,b,fun l m => (t l m).resolve_left (by rintro rfl; contradiction),by omega⟩
  · exact ⟨G,r,C,d,c,fun l m => (a l m).resolve_left (by rintro rfl; contradiction),by omega⟩

theorem Prove.finish {F k} (h : Prove F empty k) : Refutes F k := by
  obtain ⟨G,r,C,d,c,t,u⟩ := h
  have eq : C = empty := funext fun l => propext ⟨t l,False.elim⟩
  exact ⟨G,r,0,d,eq ▸ c,u⟩

theorem Prove.mono {F A k j} (h : Prove F A k) (le : k ≤ j) : Prove F A j := by
  obtain ⟨G,r,C,d,c,a,t⟩ := h
  exact ⟨G,r,C,d,c,a,Nat.le_trans t le⟩

/-- A contains the false literals outside the remaining variables L. -/
def Frame (F : CNF) (A : Clause) (L : List Nat) (v : Assignment) :=
  ∀ i, i ∉ L → Uses F i → ∀ b, v i ≠ b → A (i,b)

theorem Frame.step {F A L v i} (h : Frame F A (i :: L) v) (a : Bool) :
    Frame F (add (i,a) A) L (setVar v i (!a)) := by
  intro j hj s b ne
  by_cases eq : j = i
  · subst j
    left
    cases a <;> cases b <;> simp_all [setVar]
  · right
    exact h j (by simp [eq,hj]) s b (by simpa [setVar,eq] using ne)

theorem Frame.start {F n} (b : Bounded F n) (v) : Frame F empty (List.range n) v :=
  fun i ne s => False.elim (ne (List.mem_range.mpr (b i s)))

theorem Frame.pick {F A L v i} (h : Frame F A L v) :
    Frame F A (i :: L.erase i) v := by
  intro j ne
  exact h j (fun m => ne (by
    by_cases eq : j = i
    · simp [eq]
    · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne eq).mpr m)))

theorem tree {F A L v} (u : Unsat F) (h : Frame F A L v) :
    Prove F A (2^L.length-1) := by
  induction L generalizing v A with
  | nil =>
    have bad : ∃ C ∈ F, ¬ Sat v C := Classical.byContradiction fun hn =>
      u v (fun C c => Classical.byContradiction fun p => hn ⟨C,c,p⟩)
    obtain ⟨C,c,f⟩ := bad
    apply Prove.leaf c
    rintro ⟨i,b⟩ p
    exact h i (by simp) ⟨C,c,b,p⟩ b (fun eq => f ⟨(i,b),p,eq⟩)
  | cons i L ih =>
    have pos : 0 < 2^L.length := Nat.pow_pos (by decide)
    apply ((ih (h.step true)).split (ih (h.step false))).mono
    rw [List.length_cons,Nat.pow_succ]
    omega

theorem complete {F n} (b : Bounded F n) (u : Unsat F) : Refutes F (2^n-1) := by
  simpa using (tree u (Frame.start b (fun _ => false))).finish

end Beavers
