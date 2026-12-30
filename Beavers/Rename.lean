import Beavers.Minimal
import Beavers.Number

/-! Compact the names of the active variables of an unsatisfiable core.
To replay an ER proof in the entire input, reserve disjoint names above
the input bound for all variables outside the compact core. -/
namespace Beavers.Rename

def lit (f : Nat → Nat) (l : Lit) : Lit := (f l.1,l.2)
def image (f : Nat → Nat) (C : Clause) : Clause := fun x => ∃ l, C l ∧ lit f l = x

theorem lit_inj {f} (h : Function.Injective f) {x y} : lit f x = lit f y ↔ x = y := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  simp [lit,h.eq_iff]

theorem res {f} (h : Function.Injective f) (C D i) :
    image f (resolve C D i) = resolve (image f C) (image f D) (f i) := by
  funext l
  apply propext
  constructor
  · rintro ⟨x,⟨p,n⟩ | ⟨p,n⟩,rfl⟩
    · exact Or.inl ⟨⟨x,p,rfl⟩,fun e => n ((lit_inj h).mp e)⟩
    · exact Or.inr ⟨⟨x,p,rfl⟩,fun e => n ((lit_inj h).mp e)⟩
  · rintro (⟨⟨x,p,rfl⟩,n⟩ | ⟨⟨x,p,rfl⟩,n⟩)
    · exact ⟨x,Or.inl ⟨p,fun e => n (by rw [e]; rfl)⟩,rfl⟩
    · exact ⟨x,Or.inr ⟨p,fun e => n (by rw [e]; rfl)⟩,rfl⟩

theorem gate (f x y z) : (gates x y z).map (image f) = gates (lit f x) (lit f y) (f z) := by
  have t (L) : image f (clause L) = clause (L.map (lit f)) := by
    funext l
    simp [image,clause]
  simp [gates,t,lit,negate]

theorem replay {F G r e H f} (d : Derive F G r e) (hf : Function.Injective f)
    (base : F.map (image f) ⊆ H) (spare : ∀ i, Uses H (f i) → Uses F i) :
    ∃ J, Derive H J r e ∧ ∀ C, C ∈ J ↔ C ∈ H ∨ C ∈ G.map (image f) := by
  induction d with
  | start =>
    refine ⟨H,.start,fun C => ⟨Or.inl,?_⟩⟩
    exact fun p => p.elim id (fun t => base t)
  | @res G r e C D i prev c d p q ih =>
    obtain ⟨J,t,a⟩ := ih
    have x := (a _).mpr (Or.inr (List.mem_map_of_mem c))
    have y := (a _).mpr (Or.inr (List.mem_map_of_mem d))
    have u : image f C (f i,true) := ⟨(i,true),p,rfl⟩
    have w : image f D (f i,false) := ⟨(i,false),q,rfl⟩
    refine ⟨_,t.res x y u w,?_⟩
    intro E
    simp only [List.mem_cons,List.map_cons,a,res hf,or_left_comm]
  | @ext G r e x y z prev fresh u w ih =>
    obtain ⟨J,t,a⟩ := ih
    have nz : ¬ Uses J (f z) := by
      rintro ⟨C,c,b,p⟩
      apply fresh
      rcases (a C).mp c with h | h
      · obtain ⟨D,d,q,v⟩ := spare z ⟨C,h,b,p⟩
        exact ⟨D,prev.subset d,q,v⟩
      · obtain ⟨D,d,rfl⟩ := List.mem_map.mp h
        obtain ⟨l,r,g⟩ := p
        have eq : l = (z,b) := (lit_inj hf).mp g
        exact ⟨D,d,b,eq ▸ r⟩
    refine ⟨_,t.ext (lit f x) (lit f y) (f z) nz (fun e => u (hf e)) (fun e => w (hf e)),?_⟩
    intro E
    simp only [List.mem_append,List.map_append,a,gate,or_left_comm]

noncomputable def back (L : List Nat) (n i : Nat) : Nat :=
  if h : i < L.length then L[i] else n+i

open Small

theorem lift {F H L n k} (s : Core F empty L) (sub : F ⊆ H) (b : Bounded H n)
    (p : Refutes (F.map (renum L)) k) : Refutes H k := by
  have lt (i) (a : i ∈ L) : i < n := by
    obtain ⟨C,c,t,h⟩ := s.active i a
    exact b i ⟨C,sub c,t,h⟩
  have inj : Function.Injective (back L n) := by
    intro i j e
    unfold back at e
    split at e <;> split at e
    · exact s.nd.getElem_inj.mp e
    · rename_i h _
      have := lt _ (List.getElem_mem h); omega
    · rename_i _ h
      have := lt _ (List.getElem_mem h); omega
    · omega
  have fix (i) (a : i ∈ L) : back L n (L.idxOf i) = i := by
    have h := List.idxOf_lt_length_iff.mpr a
    simp [back,h,List.getElem_idxOf]
  have base : (F.map (renum L)).map (image (back L n)) ⊆ H := by
    intro C c
    obtain ⟨X,x,rfl⟩ := List.mem_map.mp c
    obtain ⟨D,d,rfl⟩ := List.mem_map.mp x
    have eq : image (back L n) (renum L D) = D := by
      funext l
      apply propext
      constructor
      · rintro ⟨⟨i,r⟩,⟨j,a,e,t⟩,rfl⟩
        change L.idxOf j = i at e
        subst i
        simpa [lit,fix j a] using t
      · intro t
        have a := (s.scope D d l t).resolve_left id
        exact ⟨(L.idxOf l.1,l.2),⟨l.1,a,rfl,t⟩,by simp [lit,fix _ a]⟩
    rw [eq]; exact sub d
  have spare (i) (m : Uses H (back L n i)) : Uses (F.map (renum L)) i := by
    have h : i < L.length := by
      have := b _ m
      unfold back at this
      split at this <;> omega
    have a := List.getElem_mem (l := L) h
    obtain ⟨D,d,q,t⟩ := s.active _ a
    exact ⟨_,List.mem_map_of_mem d,q,_,a,s.nd.idxOf_getElem i h,t⟩
  obtain ⟨G,r,e,d,a,t⟩ := p
  obtain ⟨J,g,h⟩ := replay d inj base spare
  have eq : image (back L n) empty = empty := by funext l; simp [image,empty]
  exact ⟨J,r,e,g,(h empty).mpr (Or.inr (List.mem_map.mpr ⟨_,a,eq⟩)),t⟩

end Beavers.Rename
