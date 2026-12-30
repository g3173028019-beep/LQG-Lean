import Init.Grind
/-! All five original frozen cross-sector edge equations, not a prescribed
scalar action. a,b are arbitrary rescaled inverse temporal/axial entries. -/
namespace LQG.Continuum.ReggeKasnerCrossFrozen
def raw (a b x y c d e : Rat) : Rat :=
 -(a+1)*b*(x^2+y^2)-2*a*b*c^2-b*(d^2+e^2)
 +2*a*b*c*(x+y)+2*b*(d*x+e*y)
theorem split_five_original_rows (a b x y c d e : Rat) :
 raw a b x y c d e =
 -a*b/2*((x-y)^2+(2*c-x-y)^2)-b*((d-x)^2+(e-y)^2) := by
  unfold raw
  grind
theorem stationary_kinetic (a b x y : Rat) :
 raw a b x y ((x+y)/2) x y= -a*b*(x-y)^2/2 := by
  unfold raw
  grind
#print axioms split_five_original_rows
end LQG.Continuum.ReggeKasnerCrossFrozen
