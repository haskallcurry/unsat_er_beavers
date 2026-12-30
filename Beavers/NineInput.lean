import Beavers.Certificate

/-! The five-variable, nine-clause witness. -/
namespace Beavers.Certificate.Nine

def inputs : List Nat := [576, 650, 41, 164, 145, 22, 290, 325, 280]
def formula := inputs.map (decode 5)

end Beavers.Certificate.Nine
