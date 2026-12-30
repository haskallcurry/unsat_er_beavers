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

/- The first triple uses blocks (1,8), (4,5), (2,3).
The second uses (0,6), (2,5), (3,4). The kernel tries both
for each signed pair of inputs, including repeated variables. -/
set_option maxHeartbeats 80000000 in
theorem obstruction : TwoObstruction formula := by
  apply Blocks.two_obstruction (P := blocks)
    (X := [[1,2,3,18,19,33,35,49,50,51], [21,25,29]]) (Y := [p,q]) (Z := [a,b])
    (X' := [[4,12,20,24,28,36,40,44,56,60], [9,10,11]]) (Y' := [a,q]) (Z' := [b,p])
    instance_ok
  all_goals decide +kernel

theorem cost {k} (p : Refutes formula k) : 16 ≤ k :=
  Blocks.cost_of_two instance_ok ordinary obstruction p

theorem lower : 16 ≤ B 6 10 := cost ((B_spec 6 10).1 _ instance_ok)

end Beavers.Certificate.SixTen
