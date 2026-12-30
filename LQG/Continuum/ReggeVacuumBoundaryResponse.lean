import Init.Grind

namespace LQG.Continuum.ReggeVacuumBoundaryResponse

theorem projectedWedgeExpansion (a b w x D : Rat) :
  (a+D*b)*(w+D*x) = a*w+D*(b*w+a*x)+D^2*b*x := by grind

theorem rimSourceDifference (k h : Rat) :
  -4*(k+h)*(1/32+k+h)-(-4*k*(1/32+k))=(-1/8-8*k)*h-4*h^2 := by grind

theorem finiteSourceSlope : -(1/8:Rat)-8*(1/512)= -9/64 := by decide +kernel

theorem reportedRefinementDifference :
  (0:Rat)<581957489/10^17 ∧
  (594269364/10^14:Rat)<(9/64)*(422591548/10^13) ∧
  (9/64:Rat)*(422591551/10^13)<594269369/10^14 := by decide +kernel

end LQG.Continuum.ReggeVacuumBoundaryResponse
