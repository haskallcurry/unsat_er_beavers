import Beavers.TseitinBound
import Beavers.GateElimination
import Beavers.ProjectionBound
import Beavers.Sparsify
import Beavers.ChargeLimit
import Beavers.Signed
import Beavers.PairCertificate
import Beavers.Bounds
import Beavers.Check
import Beavers.TwinProof

/-! Checked examples for exact dimensions. -/
namespace Beavers

private theorem simplex_six : Simplex.cost 6 = 2667 := by rw [Simplex.closed]; decide +kernel

example : Minimum (Simplex.formula 6) 2667 := by
  simpa only [simplex_six] using Simplex.minimum 6
example : Resolution.Minimum (Simplex.formula 6) 2667 := by
  simpa only [simplex_six] using Simplex.ordinary_minimum 6
example : 2667 ≤ B 63 292 := by
  simpa only [simplex_six,show Simplex.width 6 = 63 by decide,
    show Simplex.count 6 = 292 by decide] using B_simplex 6
example {n m} (p : 0 < n) (a : 5*n ≤ m) (b : m ≤ 2^n) : n^2 ≤ 6 * B n m :=
  B_quadratic p a b

example : B 0 1 = 0 := B_one 0
example : B 1 2 = 1 := exact_of_bounds (by decide)
example : B 2 3 = 2 := exact_of_bounds (by decide)
example : B 2 4 = 3 := exact_of_bounds (by decide)
example : B 3 4 = 3 := exact_of_bounds (by decide)
example : B 3 5 = 5 := exact_of_bounds (by decide)
example : B 3 6 = 5 := exact_of_bounds (by decide)
example : B 4 5 = 4 := exact_of_bounds (by decide)
example : B 4 6 = 7 := exact_of_bounds (by decide)
example : B 4 7 = 8 := exact_of_bounds (by decide)
example : B 4 8 = 11 := exact_of_bounds (by decide)
example : B 4 9 = 11 := exact_of_bounds (by decide)
example : B 4 10 = 11 := exact_of_bounds (by decide)
example : B 4 11 = 11 := exact_of_bounds (by decide)
example : B 4 12 = 12 := exact_of_bounds (by decide)
example : B 4 13 = 13 := exact_of_bounds (by decide)
example : B 4 14 = 13 := exact_of_bounds (by decide)
example : B 4 15 = 14 := exact_of_bounds (by decide)
example : B 4 16 = 15 := exact_of_bounds (by decide)
example : B 5 7 = 9 := exact_of_bounds (by decide)
example : B 5 8 = 10 := B_five_eight
example : B 6 8 = 11 := exact_of_bounds (by decide)
example : B 7 8 = 7 := exact_of_bounds (by decide)
example : B 5 9 = 13 := B_five_nine
example : B 6 9 = 13 := B_six_nine
example : B 5 10 = 15 := B_five_ten
example : B 6 10 = 16 := B_six_ten
example : Resolution.B 6 10 = 16 := Resolution.B_six_ten
example : B 7 10 = 15 := B_seven_ten
example : Resolution.B 7 10 = 15 := Resolution.exact_of_bounds (by decide)
example : 15 ≤ B 5 11 := (bounds 5 11).1
example : B 12 13 = 12 := exact_of_bounds (by decide)
example : B 12 14 = 23 := exact_of_bounds (by decide)
example : 23 ≤ B 12 15 := (bounds 12 15).1
example : B 12 15 ≤ 41 := (bounds 12 15).2
example : B 12 16 ≤ 67 := (bounds 12 16).2
example : Minimum (TwinCycle.formula 12 6) 33 := TwinCycle.minimum (by decide) (by decide)
example : 33 ≤ B 12 16 := B_twin_cycle (n := 12) (by decide)
example : 33 ≤ B 12 16 := (bounds 12 16).1
example : 21 ≤ B 6 16 := (bounds 6 16).1

example : Resolution.B 5 10 = 15 := Resolution.exact_of_bounds (by decide)
example : 33 ≤ Resolution.B 12 16 := (Resolution.bounds 12 16).1
example : Resolution.B 12 16 ≤ 67 := (Resolution.bounds 12 16).2
example {n m : Nat} (h : m ≤ 10) : B n m = Resolution.B n m := Resolution.eq_small (Or.inr h)
example {n F k} (e : Eligible n 9 F) : Refutes F k ↔ Resolution.Refutes F k :=
  Resolution.small_iff e (Or.inr (by decide))

example {n F} (e : Eligible n 10 F) : Refutes F 14 ↔ Resolution.Refutes F 14 :=
  Resolution.short_ten_iff e (by decide) (by decide)
example {F k} (e : Eligible 7 10 F) : Refutes F k ↔ Resolution.Refutes F k :=
  Resolution.ten_iff e (by decide)

end Beavers
