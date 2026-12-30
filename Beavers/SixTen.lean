import Beavers.TripleCertificate
import Beavers.SixTenOrdinary

/-! Example mu_6_10_5307 from Peitl and Szeider's SMU catalogue
(doi:10.5281/zenodo.3951546). We check the input and the ER lower
bound independently, including all possible introductions. -/
namespace Beavers.Certificate.SixTen
open Reuse

private def p : Block := [26,27,58,62]
private def q : Block := [41,43,57,61]
private def a : Block := [5,13,37,39]
private def b : Block := [6,14,22,23]

private def blocks : Blocks :=
  [[4,12,20,24,28,36,40,44,56,60], [1,2,3,18,19,33,35,49,50,51],
    a, b, p, q, [9,10,11], [53,54,55], [21,25,29], [38,42,46]]

/-- The gate can separate one of the two alternative pairs of blocks
only when it uses exactly the two coordinates excluded in that check.
The other pair survives. -/
theorem obstruction : TwoObstruction formula := by
  apply Blocks.two_obstruction (P := blocks) (X := [p,q]) (Y := [a,b])
    (Z := [[1,2,3,18,19,33,35,49,50,51], [21,25,29]])
    (Z' := [[4,12,20,24,28,36,40,44,56,60], [9,10,11]])
    (p := (2,3)) (q := (0,1)) instance_ok
  all_goals decide +kernel

theorem cost {k} (p : Refutes formula k) : 16 ≤ k :=
  Blocks.cost_of_two instance_ok ordinary obstruction p

theorem lower : 16 ≤ B 6 10 := cost ((B_spec 6 10).1 _ instance_ok)

end Beavers.Certificate.SixTen
