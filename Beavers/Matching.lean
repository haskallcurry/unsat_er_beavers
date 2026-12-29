import Beavers.Near

/-! Edges in the assignment cube. When there is no square excluded by a
single clause, every clause covers at most two vertices. Group vertices by
a clause excluding them to obtain a matching of at least 2^n-m edges. -/
namespace Beavers.Near
open Classical

def Square (F : CNF) (n : Nat) :=
  ∃ C ∈ F, ∃ v, ¬ Sat v C ∧ ∃ i < n, ∃ j < n, i ≠ j ∧ Missing C i ∧ Missing C j

structure Edge where
  x : Assignment
  y : Assignment
  dir : Nat

def Edge.good (F : CNF) (n : Nat) (e : Edge) :=
  e.dir < n ∧ e.x e.dir ≠ e.y e.dir ∧ (∀ j, j ≠ e.dir → e.x j = e.y j) ∧
  ∃ C ∈ F, ¬ Sat e.x C ∧ Missing C e.dir

def Separate (n : Nat) (e f : Edge) :=
  ∃ i < n, i ≠ e.dir ∧ i ≠ f.dir ∧ e.x i ≠ f.x i

theorem separate {e f F n} (a : Edge.good F n e) (b : Edge.good F n f)
    (diff : ∀ v ∈ [e.x,e.y], ∀ w ∈ [f.x,f.y], Apart n v w) : Separate n e f := by
  obtain ⟨_,h,t,_⟩ := a
  obtain ⟨_,g,s,_⟩ := b
  have pick (x y z : Bool) (ne : x ≠ y) : x = z ∨ y = z := by
    cases x <;> cases y <;> cases z <;> simp_all
  have ex : ∃ v ∈ [e.x,e.y], v e.dir = f.x e.dir := by
    rcases pick _ _ (f.x e.dir) h with p | p
    · exact ⟨e.x,by simp,p⟩
    · exact ⟨e.y,by simp,p⟩
  obtain ⟨v,hv,p⟩ := ex
  have ey : ∃ w ∈ [f.x,f.y], w f.dir = v f.dir := by
    rcases pick _ _ (v f.dir) g with q | q
    · exact ⟨f.x,by simp,q⟩
    · exact ⟨f.y,by simp,q⟩
  obtain ⟨w,hw,q⟩ := ey
  obtain ⟨i,hi,ne⟩ := diff v hv w hw
  have j : i ≠ f.dir := by rintro rfl; exact ne q.symm
  have r : w i = f.x i := by
    simp at hw
    rcases hw with rfl | rfl
    · rfl
    · exact (s i j).symm
  have k : i ≠ e.dir := by rintro rfl; exact ne (p.trans r.symm)
  have l : v i = e.x i := by
    simp at hv
    rcases hv with rfl | rfl
    · rfl
    · exact (t i k).symm
  exact ⟨i,hi,k,j,by rwa [← l,← r]⟩

private theorem matching_aux {F n} (no : ¬ Square F n)
    (S : CNF) (sub : S ⊆ F) (V : List Assignment) (sep : V.Pairwise (Apart n))
    (tail : ∀ v ∈ V, ∀ i, n ≤ i → v i = false)
    (cover : ∀ v ∈ V, ∃ C ∈ S, ¬ Sat v C) :
    ∃ L : List Edge, L.Pairwise (Separate n) ∧
      (∀ e ∈ L, Edge.good F n e ∧ e.x ∈ V ∧ e.y ∈ V) ∧ V.length ≤ S.length + L.length := by
  induction S generalizing V with
  | nil =>
    cases V with
    | nil => exact ⟨[],by simp⟩
    | cons v V => simpa using cover v (by simp)
  | cons C S ih =>
    let W := V.filter (fun v => decide (Sat v C))
    let U := V.filter (fun v => decide (¬ Sat v C))
    have sum : V.length = W.length + U.length := by
      clear cover tail sep
      unfold W U
      induction V with
      | nil => rfl
      | cons v V h =>
        by_cases p : Sat v C <;> simp [p] at h ⊢ <;> omega
    have ws : ∀ v ∈ W, v ∈ V ∧ Sat v C := by simp [W]
    have us : ∀ v ∈ U, v ∈ V ∧ ¬ Sat v C := by simp [U]
    have c := sub (List.mem_cons_self (a := C))
    obtain ⟨L,h,t,l⟩ := ih (List.cons_subset.mp sub).2 W (sep.filter _)
      (fun v m => tail v (ws v m).1) (by
        intro v m
        obtain ⟨D,d,p⟩ := cover v (ws v m).1
        exact ⟨D,(List.mem_cons.mp d).resolve_left (by rintro rfl; exact p (ws v m).2),p⟩)
    have old : ∀ e ∈ L, Edge.good F n e ∧ e.x ∈ V ∧ e.y ∈ V :=
      fun e m => ⟨(t e m).1,(ws _ (t e m).2.1).1,(ws _ (t e m).2.2).1⟩
    have pu : U.Pairwise (Apart n) := sep.filter _
    simp only [List.length_cons]
    by_cases small : U.length ≤ 1
    · exact ⟨L,h,old,by omega⟩
    obtain ⟨x,y,T,eq⟩ : ∃ x y T, U = x :: y :: T := by
      generalize U = R at small ⊢
      cases R with
      | nil => simp at small
      | cons x R =>
        cases R with
        | nil => simp at small
        | cons y T => exact ⟨_,_,_,rfl⟩
    rw [eq] at pu
    obtain ⟨px,py⟩ := List.pairwise_cons.mp pu
    obtain ⟨i,hi,ne⟩ := px y (by simp)
    obtain ⟨xv,xp⟩ := us x (by rw [eq]; simp)
    obtain ⟨yv,yp⟩ := us y (by rw [eq]; simp)
    have miss := missing xp yp ne
    have agree {v w} (a : v ∈ V) (b : w ∈ V) (p : ¬ Sat v C) (q : ¬ Sat w C)
        (j : Nat) (ji : j ≠ i) : v j = w j := by
      by_cases hj : j < n
      · exact byContradiction fun d => no ⟨C,c,x,xp,i,hi,j,hj,Ne.symm ji,miss,missing p q d⟩
      · exact (tail v a j (by omega)).trans (tail w b j (by omega)).symm
    have nil : T = [] := by
      apply byContradiction
      intro hn
      obtain ⟨z,m⟩ := List.exists_mem_of_ne_nil _ hn
      obtain ⟨zv,zp⟩ := us z (by rw [eq]; simp [m])
      obtain ⟨j,_,d⟩ := px z (by simp [m])
      obtain ⟨k,_,g⟩ := (List.pairwise_cons.mp py).1 z m
      have j' : j = i := byContradiction fun u => d (agree xv zv xp zp j u)
      have k' : k = i := byContradiction fun u => g (agree yv zv yp zp k u)
      subst j k
      cases hz : z i <;> simp [hz] at d g <;> exact ne (d.trans g.symm)
    let e : Edge := ⟨x,y,i⟩
    have good : Edge.good F n e := ⟨hi,ne,agree xv yv xp yp,C,c,xp,miss⟩
    refine ⟨e :: L,List.pairwise_cons.mpr ⟨?_,h⟩,?_,?_⟩
    · intro f m
      apply separate good (t f m).1
      intro v a w b
      have av : v ∈ V ∧ ¬ Sat v C := by
        simp [e] at a; rcases a with rfl | rfl
        · exact ⟨xv,xp⟩
        · exact ⟨yv,yp⟩
      have bw : w ∈ V ∧ Sat w C := by
        apply ws
        simp at b; rcases b with rfl | rfl
        · exact (t f m).2.1
        · exact (t f m).2.2
      apply byContradiction
      intro hn
      have vw : v = w := by
        funext j
        by_cases hj : j < n
        · exact byContradiction fun u => hn ⟨j,hj,u⟩
        · rw [tail v av.1 j (by omega),tail w bw.1 j (by omega)]
      exact av.2 (vw.symm ▸ bw.2)
    · intro f m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨good,xv,yv⟩
      · exact old f m
    · rw [eq,nil] at sum
      simp only [List.length_cons,List.length_nil] at sum ⊢
      omega

theorem matching {F n} (u : Unsat F) (no : ¬ Square F n) :
    ∃ L : List Edge, L.Pairwise (Separate n) ∧ (∀ e ∈ L, Edge.good F n e) ∧
      2^n ≤ F.length + L.length := by
  obtain ⟨L,h,t,l⟩ := matching_aux no F (List.Subset.refl _) (cube n) (cube_apart n)
    (fun _ m _ h => tail_false m h) (fun v _ => byContradiction fun bad =>
      u v (fun C c => byContradiction fun p => bad ⟨C,c,p⟩))
  exact ⟨L,h,fun e m => (t e m).1,by simpa using l⟩

end Beavers.Near
