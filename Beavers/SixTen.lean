import Beavers.BlockCertificate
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

private theorem checked : Blocks.Check 6 inputs blocks [p,q] a b := by decide +kernel

theorem lower : 15 ≤ B 6 10 := Blocks.lower instance_ok ordinary checked

end Beavers.Certificate.SixTen
