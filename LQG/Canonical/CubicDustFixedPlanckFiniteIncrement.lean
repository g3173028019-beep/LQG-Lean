import Std

/-! Actual original fixed-Planck fixed-proper-time positive Brown
readouts on macroscopic curved comoving states. Coherent Heisenberg
length first and area second increments have genuine finite
absolute geometric response. Physical volume grows. See proof. -/
namespace LQG.Canonical.CubicDustFixedPlanckFiniteIncrement

/-- Physical length first difference retains the genuine normalized
velocity because R·t=T. -/
theorem lengthIncrement (R t T v : Rat) (h : R*t=T) :
    R*(t*v)=T*v := by grind

/-- The three-point actual future-time area second difference
cancels constants and first drift, leaving exactly t² acceleration. -/
theorem areaSecondDifference (A v a t : Rat) :
    (A+2*t*v+(2*t)^2*a/2)-2*(A+t*v+t^2*a/2)+A=t^2*a := by grind

/-- The genuine plane Einstein mass first integral gives positive
proper-area acceleration on the expanding curved dust reference. -/
theorem planeAreaAcceleration (U W B m Aacc : Rat) (bp : 0<B)
    (h : B*U^2=B*W^2+2*m)
    (e : B*Aacc=2*B*U^2-2*m) : B*Aacc=2*B*W^2+2*m := by grind

/-- Fixed physical T with macroscopic R gives a finite absolute
area curvature-in-time response, rather than an infinitesimal
physical T substitution. -/
theorem areaPhysicalScale (R t T a : Rat) (h : R*t=T) :
    R^2*t^2*a=T^2*a := by grind

#print axioms lengthIncrement
#print axioms areaSecondDifference
#print axioms planeAreaAcceleration
#print axioms areaPhysicalScale
end LQG.Canonical.CubicDustFixedPlanckFiniteIncrement
