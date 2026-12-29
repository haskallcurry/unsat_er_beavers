import Beavers.BlockCertificate
import Beavers.SevenTenOrdinary

/-! Example rsmu/rsmu_7_10/mu_101.cnf in Peitl and Szeider's
catalogue (doi:10.5281/zenodo.3951546). The ordinary proof uses
prefixes of depth five through eight. The additional check below
rules out shorter proofs using introductions. -/
namespace Beavers.Certificate.SevenTen
open Reuse

private def p : Block := [1,33,41,49,57,65,73,75,89,91,97,105,107,113,115,121,123]
private def q : Block := [2,6,7,70,71,102,103]
private def a : Block := [53,61,117,118,119]
private def b : Block := [78,79,93,94,95,110,111]

private def blocks : Blocks :=
  [[0,4,32,36,40,44,48,56,64,68,72,88,96,100,104,112,120], p, q,
    [10,14,15,26,29,30,31], a, b, [42,46,47,50,58], [18,21,22,23,85,86,87],
    [5,37,45,69,101], [74,90,106,114,122]]

private theorem checked : Blocks.Check 7 inputs blocks [p,q] a b := by decide +kernel

theorem lower : 15 ≤ B 7 10 := Blocks.lower instance_ok ordinary checked

end Beavers.Certificate.SevenTen
