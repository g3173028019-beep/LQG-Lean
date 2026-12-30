import Init.Grind

namespace LQG.Continuum.EPRLVacuumWaveCalorimeter

/-! Incoherently rotating an actual EPRL star is different from
averaging the exponent. Three laboratory orientations reconstruct
the two gravitational-wave directions up to their common sign. -/
theorem threeAngles (q α β s d e : Rat) :
 let p:=q*s+α*d+β*e
 let t:=q*s+α*e-β*d
 let n:=q*s-α*d-β*e
 p+n=2*q*s ∧
 α*(p-n)/2-β*(t-(p+n)/2)=(α^2+β^2)*d ∧
 β*(p-n)/2+α*(t-(p+n)/2)=(α^2+β^2)*e := by
 dsimp;grind

theorem observerBel (a b : Rat) :
 2*((a/2)^2+2*(b/2)^2+(-a/2)^2)=a*a+b*b := by grind

theorem superenergyDoppler (a b z : Rat) :
 (z^2*a)^2+(z^2*b)^2=z^4*(a*a+b*b) := by grind

theorem trCoefficient (a b c x y : Rat) :
 (a*x*x+2*b*x*y+c*y*y)+(a*y*y-2*b*x*y+c*x*x) =
 (a+c)*(x*x+y*y) := by grind

end LQG.Continuum.EPRLVacuumWaveCalorimeter
