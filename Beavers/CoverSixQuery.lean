import Beavers.CoverSix
import Beavers.CoverDemand

/-! Six-variable queries use a six-bit header and seven bits per tag. -/
namespace Beavers.Small.Cover.Six

def masks : Masks := ⟨6,716,slot,code,face,first,hull,load through,load literals⟩

def read (s : Nat) : Query :=
  if s &&& 7 == 7 then .clipped (s >>> 3 &&& 7) (s >>> 6) else
    .group 7 (s &&& 7) (s >>> 3 &&& 7) (s >>> 6)

def grid := masks.grid (load db) read certify

end Beavers.Small.Cover.Six
