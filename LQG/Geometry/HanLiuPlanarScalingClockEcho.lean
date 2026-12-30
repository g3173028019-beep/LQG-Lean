/- Original planar scaling-time echo:
   exact finite Ward weight splitting, energy discriminator and
   centered small-dilation Weyl phase algebra (cleared). -/
namespace LQG.Geometry.HanLiuPlanarScalingClockEcho
open Lean.Grind
variable {R : Type} [CommRing R]

/-- C0 and the longitudinal part of C2 have common dilation weight s;
    transverse squared correction has additional s². -/
theorem scaledEnergyDefect (s C0 L P m : R) :
    (s*C0+m*(s*L+s^3*P))-s*(C0+m*(L+P))
       =m*s*(s*s-1)*P := by grind

/-- Difference of defects at the two proper-clock endpoints removes
    the common exactly conserved energy. -/
theorem echoEnergyDifference (s E D0 Dt : R) :
    (s*E+Dt)-(s*E+D0)=Dt-D0 := by grind

/-- The centered small-dilation echo has zero net linear tangent
    charge when D(t)=D(0)+t C. -/
theorem echoLinearCancellation (u t D C : R) :
    -u*t*C+u*(D+t*C)-u*D=0 := by grind

/-- Symplectic areas for the three centered echo pulses, in units
    with bracket {D,C}=c; twice the Weyl exponent is -u² t c. -/
theorem echoWeylArea (u t c : R) :
    (-u*t*u)*(-c) + (-u*t)*(-u)*(-c) + (u*t)*(-u)*(-c)
       =u*u*t*c := by grind

/-- Finite homogeneous drift coefficient splitting:
    transverse quartic correction is half the longitudinal Ward
    defect coefficient (the extra weight is -2). -/
theorem defectSplit (Cperp : R) :
    -(Cperp*(-3)+Cperp)=2*Cperp := by grind

#print axioms scaledEnergyDefect
#print axioms echoEnergyDifference
#print axioms echoLinearCancellation
#print axioms echoWeylArea
#print axioms defectSplit
end LQG.Geometry.HanLiuPlanarScalingClockEcho
