import Beavers.HardTwo

/-! A clause is saturated if every missing active literal is true at a
private point. In deficiency one any two such clauses must conflict,
even if the rest of the formula is not saturated. -/
namespace Beavers.Small
open Classical

def Spanning (F : CNF) (A : Clause) (L : List Nat) (C : Clause) :=
  ∀ l : Lit, l.1 ∈ L → ¬ C l → ∃ v, ¬ Sat v A ∧ v l.1 = l.2 ∧
    ∀ D ∈ F, D ≠ C → Sat v D

namespace Spanning

variable {F A L C D E l}

/-- A private point for a clause other than the main one passes through
a singular elimination. Consequently no new active literal can appear
on a surviving saturated clause. -/
private theorem contraction (s : Core F A L) (a : l.1 ∈ L)
    (e : E ∈ F) (p : E (flip l)) (one : freq F (flip l) = 1)
    (c : C ∈ dropLit F (flip l)) (span : Spanning F A L C) :
    Spanning (eliminate l E F) A (L.erase l.1) (reduce l E C) ∧
      ∀ j : Lit, j.1 ∈ L.erase l.1 → reduce l E C j → C j := by
  let G := eliminate l E F
  have g : Core G A (L.erase l.1) := s.elim a e p one
  have priv (j : Lit) (m : j.1 ∈ L.erase l.1) (miss : ¬ C j) :
      ∃ v, ¬ Sat v A ∧ v j.1 = j.2 ∧ ∀ X ∈ G, X ≠ reduce l E C → Sat v X := by
    obtain ⟨v,q,x,y⟩ := span j (List.mem_of_mem_erase m) miss
    refine ⟨v,q,x,?_⟩
    rintro X b ne
    obtain ⟨T,t,rfl⟩ := List.mem_map.mp b
    have d := y T (drop_sub t) (fun u => ne (by rw [u]))
    have r := y E e (by rintro rfl; exact (in_drop.mp c).2 p)
    by_cases h : T l
    · obtain ⟨i,sign⟩ := l
      cases sign
      · simpa [reduce,h] using sat_resolve i r d
      · simpa [reduce,h] using sat_resolve i d r
    simpa [reduce,h] using d
  constructor
  · intro j m h
    apply priv j m
    intro q
    apply h
    by_cases x : C l
    · exact (reduce_of_mem x _).mpr (Or.inl ⟨q,by rintro rfl; exact s.nd.not_mem_erase m⟩)
    simpa [reduce,x] using q
  · intro j m h
    apply byContradiction
    intro no
    obtain ⟨v,q,x,y⟩ := priv j m no
    apply g.cover v q
    intro X b
    by_cases eq : X = reduce l E C
    · subst X; exact ⟨j,h,x⟩
    exact y X b eq

private theorem map_inj {α β} {T : List α} {f : α → β} {c d}
    (nd : (T.map f).Nodup) (x : c ∈ T) (y : d ∈ T) (e : f c = f d) : c = d := by
  obtain ⟨i,b,rfl⟩ := List.getElem_of_mem x
  obtain ⟨j,a,rfl⟩ := List.getElem_of_mem y
  have u : i < (T.map f).length := by simpa
  have v : j < (T.map f).length := by simpa
  have eq : i = j := nd.getElem_inj (hi := u) (hj := v) |>.mp (by simpa)
  subst j; rfl

theorem conflict (s : Core F A L) (one : F.length = L.length+1)
    (c : C ∈ F) (d : D ∈ F) (ne : C ≠ D) (u : Spanning F A L C) (v : Spanning F A L D) :
    ∃ j : Lit, j.1 ∈ L ∧ C j ∧ D (flip j) := by
  induction L using (measure (fun K : List Nat => K.length)).wf.induction generalizing F C D with
  | h L ih =>
    have two : 2 ≤ F.length := (show [C,D].Nodup by simp [ne]).length_le_of_subset
      (by simp [List.cons_subset,c,d])
    obtain ⟨i,a,b⟩ := s.one_low (by omega) one
    have x := occurs_iff.mp (s.occurs (l := (i,true)) a)
    have y := occurs_iff.mp (s.occurs (l := (i,false)) a)
    unfold degree at b
    by_cases ct : C (i,true) ∧ D (i,false)
    · exact ⟨(i,true),a,ct⟩
    by_cases cf : C (i,false) ∧ D (i,true)
    · exact ⟨(i,false),a,cf⟩
    obtain ⟨l,m,no,miss,lo⟩ : ∃ l : Lit, l.1 ∈ L ∧ ¬ C (flip l) ∧ ¬ D (flip l) ∧
        freq F (flip l) = 1 := by
      by_cases ct' : C (i,true)
      · exact ⟨(i,true),a,(s.live C c).opposite ct',fun t => ct ⟨ct',t⟩,by simp [flip]; omega⟩
      by_cases dt' : D (i,true)
      · exact ⟨(i,true),a,fun t => cf ⟨t,dt'⟩,(s.live D d).opposite dt',by simp [flip]; omega⟩
      exact ⟨(i,false),a,ct',dt',by simp [flip]; omega⟩
    obtain ⟨E,e,p⟩ := s.occurs (l := flip l) m
    have g := s.elim m e p lo
    have cm := in_drop.mpr (show C ∈ F ∧ ¬ C (flip l) from ⟨c,no⟩)
    have dm := in_drop.mpr (show D ∈ F ∧ ¬ D (flip l) from ⟨d,miss⟩)
    obtain ⟨uc,rc⟩ := contraction s m e p lo cm u
    obtain ⟨vd,rd⟩ := contraction s m e p lo dm v
    have := List.length_erase_of_mem m
    have := freq_add F (flip l)
    obtain ⟨j,r,h,t⟩ := ih _ (by change (L.erase l.1).length < L.length; omega)
      g (by simp only [eliminate,List.length_map]; omega)
      (List.mem_map_of_mem cm) (List.mem_map_of_mem dm)
      (fun eq => ne (map_inj g.nodup cm dm eq)) uc vd
    exact ⟨j,List.mem_of_mem_erase r,rc _ r h,rd _ r t⟩

end Spanning

/-- Two clauses with the opposite of the satisfied literal still have
all their private points in the restriction. -/
theorem Core.side_conflict {F A L l K C D} (s : Core F A L) (sat : Saturated F A L)
    (g : Core (dropLit F l) (add (flip l) A) K) (sub : K ⊆ L.erase l.1)
    (one : (dropLit F l).length = K.length+1)
    (c : C ∈ F) (d : D ∈ F) (ne : C ≠ D) (p : C (flip l)) (q : D (flip l)) :
    ∃ j : Lit, j.1 ∈ K ∧ C j ∧ D (flip j) := by
  have span {E} (e : E ∈ F) (t : E (flip l)) : Spanning (dropLit F l) (add (flip l) A) K E := by
    intro j m miss
    obtain ⟨v,n,u,w,b⟩ := Cover.witness s sat (List.mem_of_mem_erase (sub m)) e miss
    refine ⟨v,?_,u,fun _ x => b _ (drop_sub x)⟩
    rintro ⟨i,h,z⟩
    rcases h with rfl | h
    · exact w ⟨_,t,z⟩
    exact n ⟨_,h,z⟩
  exact Spanning.conflict g one (in_drop.mpr ⟨c,fun a => (s.live C c).opposite a p⟩)
    (in_drop.mpr ⟨d,fun a => (s.live D d).opposite a q⟩) ne (span c p) (span d q)

end Beavers.Small
