import Beavers.PairCertificate

/-! A five-variable instance and the pairs that obstruct an essential
single extension. As in the certificate tables, the bits at 2i and
2i+1 encode the negative and positive literals respectively. -/
namespace Beavers.Certificate.Nine

def inputs : List Nat := [576, 650, 41, 164, 145, 22, 290, 325, 280]
def formula := inputs.map (decode 5)

def points : List (Nat × Nat) :=
  [(422,426), (341,357), (342,598), (346,602), (362,618),
   (361,617), (661,597), (666,682), (678,613)]

theorem gate : GateWeight formula 9 :=
  gate_of_pairs (points := points) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide)

end Beavers.Certificate.Nine
