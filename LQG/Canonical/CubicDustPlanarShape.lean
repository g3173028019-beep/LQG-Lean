import Std
namespace LQG.Canonical.CubicDustPlanarShape
def fourSymDet (a b c d : Rat) := 4*a*d-(b+c)^2
theorem signed_contraction (a b c d : Rat) : 4*(a*d-b*c)-(b-c)^2=fourSymDet a b c d := by unfold fourSymDet; grind
theorem frame_rotation (u v : Rat) : fourSymDet u v (-v) u=4*u^2 := by unfold fourSymDet; grind
theorem metric_shape (p q r : Rat) : -2*fourSymDet p q r (-p)=8*p^2+2*(q+r)^2 := by unfold fourSymDet; grind
theorem transverse_trace (s a d : Rat) (h:s=a+d) : (s-2*a)+(s-2*d)=0 := by grind
end LQG.Canonical.CubicDustPlanarShape
