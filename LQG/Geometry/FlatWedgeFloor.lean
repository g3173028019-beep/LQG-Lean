import Std
/-! Magnetic wedge inverse has only polynomial growth independent of signed volume gap. -/
namespace LQG.Geometry.FlatWedgeFloor
open Lean.Grind Std
def W (a b d:Rat):Rat:=a*(a+1)*b*(b+1)-d*(d+1)
theorem floor (a b d:Rat) (b0:0≤b) (ba:b≤a) (size:1≤a+b) (lo: -b*(a+1)≤d) (hi:d≤a*b) : a*b≤W a b d := by
 have ab:=OrderedRing.mul_nonneg (show 0≤a by grind) b0
 have u:=OrderedRing.mul_nonneg ab (show 0≤a+b-1 by grind)
 have bq:=OrderedRing.mul_nonneg b0 (show 0≤a+1 by grind)
 have l:=OrderedRing.mul_nonneg bq (show 0≤a-b by grind)
 unfold W
 by_cases s:0≤2*d+1
 · have q:=OrderedRing.mul_nonneg (show 0≤a*b-d by grind) (show 0≤a*b+d+1 by grind)
   grind
 · have q:=OrderedRing.mul_nonneg (show 0≤d+b*(a+1) by grind) (show 0≤b*(a+1)-d-1 by grind)
   grind
#print axioms floor
end LQG.Geometry.FlatWedgeFloor
