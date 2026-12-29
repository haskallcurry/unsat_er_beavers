import Beavers.Bounds

/-! Checked examples. Use `Beavers.bounds n m` for other budgets. -/
namespace Beavers

example : B 0 0 = 0 := exact_of_bounds (by decide)
example : B 1 2 = 1 := exact_of_bounds (by decide)
example : B 2 3 = 2 := exact_of_bounds (by decide)
example : B 2 4 = 3 := exact_of_bounds (by decide)
example : B 3 5 = 5 := exact_of_bounds (by decide)
example : B 3 6 = 5 := exact_of_bounds (by decide)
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

example : B 5 8 = 11 := exact_of_bounds (by decide)
example : B 6 8 = 11 := exact_of_bounds (by decide)
example (n : Nat) (hn : 4 ≤ n) : B n 8 = 11 := B_eight hn

example : 13 ≤ B 5 9 := Certificate.Nine.lower
example : 20 ≤ B 6 16 := (bounds 6 16).1

end Beavers
