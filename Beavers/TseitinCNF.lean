import Beavers.TseitinParity
import Beavers.TseitinCuts
import Beavers.Literals

/-! A width-three Tseitin formula. Accumulate the parity of the edges
at each vertex one XOR at a time, then require the designated charge.
These accumulator variables and all their clauses count as input. -/
namespace Beavers.Tseitin
open Classical
noncomputable section

variable {E : Graph} {n i a b s x y z : Nat} {S V T : List Nat} {v w : Assignment}
  {C : Clause} {u : Bool}

def wire (E : Graph) (a j : Nat) := E.length + ((cap+1)*a+j)
def variables (s : Nat) (E : Graph) := E.length + (cap+1)*(3*s)

def test (x y z : Nat) (b c : Bool) :=
  clause [(x,!b),(y,!c),(z,b ^^ c)]

def xorCNF (x y z : Nat) : CNF :=
  [test x y z false false,test x y z false true,test x y z true false,test x y z true true]

def chain (E : Graph) (a : Nat) : List Nat → CNF
  | [] => [clause [(wire E a 0,false)]]
  | i::S => xorCNF i (wire E a S.length) (wire E a (S.length+1)) ++ chain E a S

def last (E : Graph) (a : Nat) := clause [(wire E a (star E a).length,charge a)]
def vertex (E : Graph) (a : Nat) := last E a :: chain E a (star E a)
def formula (s : Nat) (E : Graph) := (List.range (3*s)).flatMap (vertex E)

@[simp] theorem unit_iff : Sat v (clause [(x,u)]) ↔ v x = u := by simp [Sat,clause]

private theorem test_iff (b c) :
    Sat v (test x y z b c) ↔ (v x = b → v y = c → v z = (b ^^ c)) := by
  simp [Sat,test,clause]
  cases b <;> cases c <;> cases v x <;> cases v y <;> simp

theorem xor_iff : Models v (xorCNF x y z) ↔ v z = (v x ^^ v y) := by
  simp only [Models,xorCNF,List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,
    forall_eq,test_iff]
  cases v x <;> cases v y <;> simp

theorem chain_result (h : Models v (chain E a S)) : v (wire E a S.length) = parity v S := by
  induction S with
  | nil => exact unit_iff.mp (h _ List.mem_cons_self)
  | cons i S ih =>
    rw [chain] at h
    have q := ih (fun C c => h C (List.mem_append_right _ c))
    have p : Models v (xorCNF i (wire E a S.length) (wire E a (S.length+1))) :=
      fun C c => h C (List.mem_append_left _ c)
    rw [List.length_cons,xor_iff.mp p,q,parity]

theorem unsat (p : 0 < s) (ok : Valid (3*s) E) : Unsat (formula s E) := by
  intro v m
  apply impossible ok (by omega) v
  intro a t
  have h : Models v (vertex E a) := fun C c => m C (List.mem_flatMap.mpr ⟨a,t,c⟩)
  have z : Models v (chain E a (star E a)) := fun C c => h C (List.mem_cons_of_mem _ c)
  exact (chain_result z).symm.trans (unit_iff.mp (h _ List.mem_cons_self))

private theorem chain_size (E a S) : (chain E a S).length = 1+4*S.length := by
  induction S with
  | nil => rfl
  | cons i S ih =>
    rw [chain,List.length_append,ih,List.length_cons]
    have h (x y z) : (xorCNF x y z).length = 4 := rfl
    rw [h]; omega

theorem clause_count (s : Nat) (E : Graph) : (formula s E).length ≤ 6*s + 8*E.length := by
  have t (V : List Nat) : (V.flatMap (vertex E)).length =
      2*V.length + 4*Averaging.mass V (fun a => (star E a).length) := by
    induction V with
    | nil => simp
    | cons a V ih =>
      rw [List.flatMap_cons,List.length_append,vertex,List.length_cons,chain_size,
        List.length_cons,Averaging.mass_cons,ih]
      omega
  unfold formula
  rw [t,List.length_range]
  have := incidences E (List.range (3*s)) List.nodup_range
  omega

def Short (n : Nat) (C : Clause) :=
  ∃ L : List Lit, C = clause L ∧ L.length ≤ 3 ∧ ∀ l ∈ L, l.1 < n

theorem Short.bound (h : Short n C) : ∀ l, C l → l.1 < n := by
  obtain ⟨L,rfl,_,q⟩ := h
  exact q

theorem Short.width (h : Short n C) : literalWidth n C ≤ 3 := by
  obtain ⟨L,nd,_,e,l⟩ := literalWidth_list h.bound
  obtain ⟨T,m,len,_⟩ := h
  have s : L ⊆ T := fun i p => show clause T i from m ▸ (show C i from e ▸ p)
  rw [← l]; exact Nat.le_trans (nd.length_le_of_subset s) len

private theorem wire_lt (ha : a < 3*s) (u : i ≤ cap) :
    wire E a i < variables s E := by
  unfold wire variables cap at *
  omega

private theorem test_short (p : x < n) (q : y < n) (r : z < n) (b c) :
    Short n (test x y z b c) :=
  ⟨_,rfl,by simp,by simp [p,q,r]⟩

private theorem chain_short (ha : a < 3*s) (len : S.length ≤ cap)
    (bound : ∀ i ∈ S, i < E.length) (m : C ∈ chain E a S) : Short (variables s E) C := by
  induction S with
  | nil =>
    simp [chain] at m
    subst C
    exact ⟨_,rfl,by simp,by simp [wire_lt ha (Nat.zero_le cap)]⟩
  | cons i S ih =>
    rw [List.length_cons] at len
    rw [chain] at m
    rcases List.mem_append.mp m with h | h
    · have p : i < variables s E := Nat.lt_of_lt_of_le (bound i List.mem_cons_self)
        (Nat.le_add_right ..)
      have good := test_short p (wire_lt (E := E) ha (Nat.le_of_succ_le len))
        (wire_lt (E := E) ha len)
      simp [xorCNF] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact good _ _
    exact ih (by omega) (fun j t => bound _ (List.mem_cons_of_mem _ t)) h

theorem short (deg : ∀ a, (star E a).length ≤ cap) (m : C ∈ formula s E) :
    Short (variables s E) C := by
  obtain ⟨a,t,h⟩ := List.mem_flatMap.mp m
  have ha := List.mem_range.mp t
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨_,rfl,by simp,by simp [wire_lt ha (deg a)]⟩
  exact chain_short ha (deg a) (fun _ m => index_bound m) h

theorem bounded (deg : ∀ a, (star E a).length ≤ cap) (s : Nat) :
    Bounded (formula s E) (variables s E) := by
  rintro i ⟨C,m,b,h⟩
  exact (short deg m).bound (i,b) h

end
end Beavers.Tseitin
