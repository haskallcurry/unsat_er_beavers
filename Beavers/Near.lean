import Beavers.Number
import Beavers.Packing

namespace Beavers.Near
open Classical

def Missing (C : Clause) (i : Nat) := ∀ b, ¬ C (i,b)

theorem power {i : Nat} {L : List Nat} (h : i ∈ L) :
    2^L.length = 2^(L.erase i).length * 2 := by
  have pos := List.length_pos_of_mem h
  have e : L.length = (L.erase i).length + 1 := by rw [List.length_erase_of_mem h]; omega
  exact (congrArg (fun k => 2^k) e).trans (Nat.pow_succ ..)

/-- Follow a falsifying assignment until only the missing variable remains.
The final resolution on that branch can be omitted. -/
theorem save {F A L v C j} (u : Unsat F) (h : Frame F A L v) (c : C ∈ F)
    (bad : ¬ Sat v C) (m : Missing C j) (mem : j ∈ L) :
    Prove F A (2^L.length-2) := by
  induction L using (measure (fun L : List Nat => L.length)).wf.induction generalizing A with
  | h L ih =>
    by_cases ex : ∃ i ∈ L, i ≠ j
    · obtain ⟨i,a,ne⟩ := ex
      have z : j ∈ L.erase i := (List.mem_erase_of_ne (Ne.symm ne)).mpr mem
      have lt : (L.erase i).length < L.length := by
        have := List.length_pos_of_mem a
        rw [List.length_erase_of_mem a]; omega
      have t : Frame F (add (i,!v i) A) (L.erase i) v := by
        have e : setVar v i (!(!v i)) = v := by
          funext k
          by_cases eq : k = i <;> simp [setVar,eq]
        simpa only [e] using (h.pick (i := i)).step (!v i)
      have p := ih _ lt t z
      have q := tree u ((h.pick (i := i)).step (v i))
      have pos : 2 ≤ 2^(L.erase i).length :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (List.length_pos_of_mem z)
      have e := power a
      cases hv : v i <;> rw [hv] at p q
      · exact (p.split q).mono (by omega)
      · exact (q.split p).mono (by omega)
    · apply Prove.leaf c
      rintro ⟨i,b⟩ p
      have ne : i ≠ j := by rintro rfl; exact m b p
      exact h i (fun a => ex ⟨i,a,ne⟩) ⟨C,c,b,p⟩ b (fun eq => bad ⟨(i,b),p,eq⟩)

def ShortAt (F : CNF) (n i : Nat) (a : Bool) :=
  ∃ C ∈ F, ∃ j < n, j ≠ i ∧ Missing C j ∧ ∃ v, ¬ Sat v C ∧ v i = a

theorem two {F n i} (b : Bounded F n) (u : Unsat F) (hi : i < n)
    (s : ∀ a, ShortAt F n i a) : Refutes F (2^n-3) := by
  let L := (List.range n).erase i
  have branch (a : Bool) : Prove F (add (i,a) empty) (2^L.length-2) := by
    obtain ⟨C,c,j,hj,ne,m,v,bad,e⟩ := s (!a)
    have eq : setVar v i (!a) = v := by
      funext k
      by_cases h : k = i <;> simp [setVar,h,e]
    have t := ((Frame.start b v).pick (i := i)).step a
    rw [eq] at t
    exact save u t c bad m ((List.mem_erase_of_ne ne).mpr (List.mem_range.mpr hj))
  obtain ⟨_,_,j,hj,ne,_⟩ := s true
  have z : j ∈ L := (List.mem_erase_of_ne ne).mpr (List.mem_range.mpr hj)
  have pos : 2 ≤ 2^L.length :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (List.length_pos_of_mem z)
  have e : 2^n = 2^L.length * 2 := by simpa [L] using power (List.mem_range.mpr hi)
  exact ((branch true).split (branch false)).finish.mono (by omega)

def cube : Nat → List Assignment
  | 0 => [fun _ => false]
  | n+1 => (cube n).map (fun v => setVar v n false) ++
           (cube n).map (fun v => setVar v n true)

@[simp] theorem cube_length (n) : (cube n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cube,ih,Nat.pow_succ]; omega

def Apart (n : Nat) (v w : Assignment) := ∃ i < n, v i ≠ w i

theorem cube_apart (n) : (cube n).Pairwise (Apart n) := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    have step (a) : ((cube n).map (fun v => setVar v n a)).Pairwise (Apart (n+1)) := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp ?_ ih
      rintro v w ⟨i,h,ne⟩
      exact ⟨i,by omega,by simpa [setVar,Nat.ne_of_lt h] using ne⟩
    refine List.pairwise_append.mpr ⟨step _,step _,?_⟩
    intro v hv w hw
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hw
    exact ⟨n,by omega,by simp [setVar]⟩

theorem tail_false {n v} (h : v ∈ cube n) {i} (hi : n ≤ i) : v i = false := by
  induction n generalizing v with
  | zero => simp [cube] at h; simp [h]
  | succ n ih =>
    rcases List.mem_append.mp h with m | m <;>
      obtain ⟨w,p,rfl⟩ := List.mem_map.mp m <;>
      simp [setVar,show i ≠ n by omega,ih p (by omega)]

theorem missing {C v w i} (p : ¬ Sat v C) (q : ¬ Sat w C) (ne : v i ≠ w i) :
    Missing C i := by
  intro b c
  have a : v i ≠ b := fun e => p ⟨(i,b),c,e⟩
  have d : w i ≠ b := fun e => q ⟨(i,b),c,e⟩
  cases b <;> simp_all

theorem one {F n} (b : Bounded F n) (u : Unsat F) (l : F.length < 2^n) :
    Refutes F (2^n-2) := by
  apply byContradiction
  intro no
  have pk : Packing F (cube n) := by
    refine List.Pairwise.imp ?_ (cube_apart n)
    rintro v w ⟨i,h,ne⟩ C c
    exact or_iff_not_imp_left.mpr fun p => byContradiction fun q => no (by
      simpa using (save u (Frame.start b v) c p (missing p q ne) (List.mem_range.mpr h)).finish)
  have := pk.size (List.Subset.refl _) u
  rw [cube_length] at this
  omega

/-- Unless some split saves on both sides, every pair of vertices
excluded by a single clause includes the same central vertex. -/
theorem two_of_length {F n} (b : Bounded F n) (u : Unsat F) (l : F.length + 1 < 2^n) :
    Refutes F (2^n-3) := by
  apply byContradiction
  intro no
  let center : Assignment := fun i => decide (i < n ∧ ShortAt F n i true)
  have forced {i a} (hi : i < n) (h : ShortAt F n i a) : a = center i := by
    cases a
    · have ne : ¬ ShortAt F n i true := fun p => no (two b u hi (by rintro (_|_) <;> assumption))
      simp [center,ne]
    · simp [center,hi,h]
  have pk : Packing F ((cube n).erase center) := by
    refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.sublist List.erase_sublist (cube_apart n))
    rintro v w hv hw ⟨j,hj,ne⟩ C c
    apply or_iff_not_imp_left.mpr
    intro p
    apply byContradiction
    intro q
    have m := missing p q ne
    have eq {x} (hx : x ∈ (cube n).erase center) (bad : ¬ Sat x C) (e : x j = center j) :
        x = center := by
      funext i
      by_cases ji : j = i
      · exact ji ▸ e
      by_cases hi : i < n
      · exact forced hi ⟨C,c,j,hj,ji,m,x,bad,rfl⟩
      · have tail := tail_false (List.mem_of_mem_erase hx) (Nat.le_of_not_lt hi)
        simp [tail,center,hi]
    have nd : (cube n).Nodup := List.Pairwise.imp (by
      rintro x y ⟨i,_,h⟩ rfl; contradiction) (cube_apart n)
    have nv : v j ≠ center j := fun e => nd.not_mem_erase (eq hv p e ▸ hv)
    have nw : w j ≠ center j := fun e => nd.not_mem_erase (eq hw q e ▸ hw)
    cases e : center j <;> simp_all
  have t := pk.size (List.Subset.refl _) u
  rw [List.length_erase,cube_length] at t
  split at t <;> omega

end Beavers.Near
