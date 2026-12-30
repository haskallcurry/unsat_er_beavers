import Beavers.Prefix

/-! Split a large prefix check at a fixed depth. Each batch contains a
slice of the same list of pending searches. The kernel checks the
slices separately so it can release intermediate terms between them. -/
namespace Beavers.Certificate.Prefix

structure Job where
  clauses : List Nat
  moves : List Nat
  mask : Nat
  depth : Nat

variable (N db size : Nat) (backup : List Nat → List Nat → Bool)

def Job.run (j : Job) := testWith N db size backup j.clauses j.moves j.mask j.depth

private def successors (L : List Nat) (mask d : Nat) : List Nat → List Job
  | [] => []
  | r :: tail => ⟨r :: L, newMoves N r L tail, mask &&& lookup db size r, d⟩ ::
      successors L mask d tail

/-- Only split when the nonempty-clause guard is already satisfied. -/
def Job.split (j : Job) : List Job :=
  match j.depth with
  | 0 => [j]
  | d+1 => if j.mask != 0 || j.clauses.all (· != 0) then
      successors N db size j.clauses j.mask d j.moves
    else [j]

theorem Job.run_split (j : Job) :
    (j.split N db size).all (Job.run N db size backup) = j.run N db size backup := by
  obtain ⟨L,moves,mask,_ | d⟩ := j
  · simp [Job.split]
  simp only [Job.split]
  split
  · rename_i h
    simp only [Job.run,testWith,h,Bool.true_and]
    induction moves with
    | nil => rfl
    | cons r tail ih =>
      rw [successors,List.all_cons,visit,ih]
      rfl
  · simp

def batches (j : Job) :=
  (j.split N db size).flatMap (Job.split N db size)

theorem batches_ok {j : Job} (h : (batches N db size j).all (Job.run N db size backup)) :
    j.run N db size backup := by
  rw [← Job.run_split]
  rw [batches,List.all_eq_true] at h
  apply List.all_eq_true.mpr
  intro t m
  rw [← Job.run_split]
  exact List.all_eq_true.mpr fun k a => h _ (List.mem_flatMap.mpr ⟨t,m,a⟩)

theorem check_slice {f : Job → Bool} {jobs : List Job} {i k : Nat}
    (here : ((jobs.drop i).take k).all f)
    (after : (jobs.drop (i+k)).all f) : (jobs.drop i).all f := by
  rw [← List.drop_drop] at after
  have h : ((jobs.drop i).take k ++ (jobs.drop i).drop k).all f := by
    rw [List.all_append,here,after]; rfl
  simpa only [List.take_append_drop] using h

end Beavers.Certificate.Prefix
