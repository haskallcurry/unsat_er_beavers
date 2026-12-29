import Beavers.Minimal

/-! Saturate a minimal unsatisfiable formula by adding literals while
preserving unsatisfiability. Every one-variable restriction of the
result is minimal, and proofs can be pulled back to the original. -/
namespace Beavers.Small
open Classical

theorem Core.nodup {F A L} (s : Core F A L) : F.Nodup := by
  have aux (H : CNF) (w : ∀ T : CNF, T ⊆ H → H ⊆ T → H.length ≤ T.length) : H.Nodup := by
    induction H with
    | nil => simp
    | cons C H ih =>
      have u : C ∉ H := fun c => by
        have := w H (List.subset_cons_of_subset _ (List.Subset.refl _))
          (List.cons_subset.mpr ⟨c,List.Subset.refl _⟩)
        simp at this; omega
      refine List.nodup_cons.mpr ⟨u,ih ?_⟩
      intro T a b
      simpa using w _ (List.cons_subset_cons _ a) (List.cons_subset_cons _ b)
  exact aux F fun T a b => s.minimal T a ⟨s.valid,fun v q m => s.cover v q fun C c => m C (b c)⟩

def Saturated (F A) (L : List Nat) :=
  ∀ l : Lit, l.1 ∈ L → Minimal (dropLit F l) (add (flip l) A)

private noncomputable def enlarge (G : CNF) (l : Lit) (C : Clause) : Clause :=
  if C ∈ G then C else add l C

private theorem stays (G l C) : Below C (enlarge G l C) := by
  intro k p
  unfold enlarge
  split
  · exact p
  · exact Or.inr p

private theorem counts (F G l j) : freq F j ≤ freq (F.map (enlarge G l)) j := by
  induction F with
  | nil => simp [freq]
  | cons C F ih =>
    by_cases p : C j
    · have h := stays G l C _ p
      simp [freq,h,p] at ih ⊢; omega
    · by_cases h : enlarge G l C j <;> simp [freq,h,p] at ih ⊢ <;> omega

private theorem more {F G l C} (c : C ∈ F) (n : ¬ C l) (u : C ∉ G) :
    freq F l < freq (F.map (enlarge G l)) l := by
  induction F with
  | nil => contradiction
  | cons D F ih =>
    rcases List.mem_cons.mp c with rfl | m
    · have q : enlarge G l C l := by simp [enlarge,u,add]
      have h := counts F G l l
      simp [freq,n,q] at h ⊢; omega
    have := ih m
    by_cases p : D l
    · have h := stays G l D _ p
      simp [freq,h,p] at this ⊢; omega
    · by_cases h : enlarge G l D l <;> simp [freq,h,p] at this ⊢ <;> omega

private noncomputable def room (F : CNF) (L : List Nat) := (L.map (branches F)).sum

private theorem less_room {F G l L} (a : l.1 ∈ L)
    (lt : freq F l < freq (F.map (enlarge G l)) l) : room (F.map (enlarge G l)) L < room F L := by
  have noMore (i) : branches (F.map (enlarge G l)) i ≤ branches F i := by
    have p := freq_add (F.map (enlarge G l)) (i,true)
    have q := freq_add (F.map (enlarge G l)) (i,false)
    have := counts F G l (i,true)
    have := counts F G l (i,false)
    have := freq_add F (i,true)
    have := freq_add F (i,false)
    rw [List.length_map] at p q
    unfold branches; omega
  have strict : branches (F.map (enlarge G l)) l.1 < branches F l.1 := by
    obtain ⟨i,b⟩ := l
    have p := freq_add (F.map (enlarge G (i,b))) (i,true)
    have q := freq_add (F.map (enlarge G (i,b))) (i,false)
    have := counts F G (i,b) (i,true)
    have := counts F G (i,b) (i,false)
    have := freq_add F (i,true)
    have := freq_add F (i,false)
    rw [List.length_map] at p q
    cases b <;> simp only [branches] <;> omega
  have le (R) : room (F.map (enlarge G l)) R ≤ room F R := by
    induction R with
    | nil => simp [room]
    | cons i R ih => exact Nat.add_le_add (noMore i) ih
  induction L with
  | nil => contradiction
  | cons i L ih =>
    rcases List.mem_cons.mp a with e | a
    · subst i
      exact Nat.add_lt_add_of_lt_of_le strict (le _)
    · exact Nat.add_lt_add_of_le_of_lt (noMore i) (ih a)

/-- Saturation preserves all existing literal occurrences. -/
theorem Core.saturate_freq {F A L} (s : Core F A L) :
    ∃ G, Core G A L ∧ Saturated G A L ∧ G.length = F.length ∧ Strengthens F G ∧
      ∀ l, freq F l ≤ freq G l := by
  induction F using (measure (fun X => room X L)).wf.induction with
  | h F ih =>
    by_cases sat : Saturated F A L
    · exact ⟨F,s,sat,rfl,(fun C c => ⟨C,c,fun _ p => p⟩),fun _ => Nat.le_refl _⟩
    obtain ⟨l,a,G,g,b,lt⟩ : ∃ l : Lit, l.1 ∈ L ∧ ∃ G : CNF, G ⊆ dropLit F l ∧
        State G (add (flip l) A) ∧ G.length < (dropLit F l).length :=
      byContradiction fun no => sat (fun l a G g b => Nat.le_of_not_gt fun lt =>
        no ⟨l,a,G,g,b,lt⟩)
    obtain ⟨D,d,u⟩ : ∃ D ∈ dropLit F l, D ∉ G :=
      byContradiction fun no => Nat.not_le_of_lt lt ((s.nodup.sublist List.filter_sublist).length_le_of_subset
        (fun D c => byContradiction fun m => no ⟨D,c,m⟩))
    obtain ⟨c,n⟩ := in_drop.mp d
    let T := F.map (enlarge G l)
    have h : Strengthens F T := by
      intro E e
      obtain ⟨X,x,rfl⟩ := List.mem_map.mp e
      exact ⟨X,x,stays G l X⟩
    have len : T.length = F.length := List.length_map _
    have z : State T A := by
      refine ⟨s.valid,?_⟩
      intro v bad m
      by_cases value : v l.1 = l.2
      · apply b.cover v
        · rintro ⟨k,rfl | p,q⟩
          · simp [flip,value] at q
          · exact bad ⟨k,p,q⟩
        · intro X x
          have t := m _ (List.mem_map_of_mem (drop_sub (g x)))
          simpa [enlarge,x] using t
      · apply s.cover v bad
        intro X x
        have t := m _ (List.mem_map_of_mem x)
        unfold enlarge at t
        split at t
        · exact t
        obtain ⟨j,rfl | p,q⟩ := t
        · contradiction
        · exact ⟨j,p,q⟩
    have problem : Problem T A L := by
      refine ⟨z,s.nd,s.free,?_⟩
      intro E e j p
      obtain ⟨X,x,rfl⟩ := List.mem_map.mp e
      unfold enlarge at p
      split at p
      · exact s.scope X x j p
      rcases p with rfl | p
      · exact Or.inr a
      · exact s.scope X x j p
    have core : Core T A L := by
      refine ⟨problem,h.minimal len s.minimal,?_⟩
      intro i r
      obtain ⟨C,m,j,p⟩ := s.active i r
      exact ⟨_,List.mem_map_of_mem m,j,stays G l C _ p⟩
    obtain ⟨J,t,y,e,w,freqLe⟩ := ih T (less_room a (more c n u)) core
    refine ⟨J,t,y,e.trans len,?_,fun j => Nat.le_trans (counts F G l j) (freqLe j)⟩
    intro E m
    obtain ⟨C,c,p⟩ := w E m
    obtain ⟨D,d,q⟩ := h C c
    exact ⟨D,d,fun j r => p _ (q _ r)⟩

theorem Core.saturate {F A L} (s : Core F A L) :
    ∃ G, Core G A L ∧ Saturated G A L ∧ G.length = F.length ∧ Strengthens F G := by
  obtain ⟨G,g,t,e,w,_⟩ := s.saturate_freq
  exact ⟨G,g,t,e,w⟩

end Beavers.Small
