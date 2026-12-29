import Beavers.BlockCertificate
import Beavers.FiveTenOrdinary

/-! Ten private blocks for the five-variable example. Blocks 3 and 7
form one family, blocks 5 and 9 another, numbering from zero.
Check both original coordinates and possible gate outputs. Index 5 is
constant false and also represents any unused variable. -/
namespace Beavers.Certificate.FiveTen
open Reuse

private def p : Block := [6,7,23]
private def q : Block := [16,18,20]
private def a : Block := [10,14,26]
private def b : Block := [28,29,31]

private def blocks : Blocks :=
  [[0,2,3], [4,12], [5,17,21], p, [8,24,25], a, [11,13,15], q, [19,27], b]

private theorem checked : Blocks.Check 5 inputs blocks [p,q] a b := by decide +kernel

theorem obstruction : Obstruction formula 10 :=
  Blocks.obstruction instance_ok checked

theorem lower : 15 ≤ B 5 10 := Blocks.lower instance_ok ordinary checked

end Beavers.Certificate.FiveTen
