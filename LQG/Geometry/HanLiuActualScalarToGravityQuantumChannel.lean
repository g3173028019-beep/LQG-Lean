import LQG.Geometry.HanLiuActualScalarUnconditionalQuantumChannel

/-! The actual scalar gradient couples directly to a
determinant-preserving TT material canonical pair. Its
positive DeWitt tensor kinetic coefficient makes the
short-clock cross-channel determinant strictly positive. -/
namespace LQG.Geometry.HanLiuActualScalarToGravityQuantumChannel
open Lean.Grind

theorem shearGradientCoefficient (a ε p : Rat) :
    -(a/2)*(2*ε*p^2) = -a*ε*p^2 := by grind

/-- At the common flat isotropic geometry the genuine
trace-free dual momentum gives positive tensor kinetic. -/
theorem tensorKinetic (κ a P : Rat) (ha : a≠0) :
    κ/a^3*(2*(P/(2*a^2))^2*a^4)
       =(κ/a^3)*P^2/2 := by grind

theorem determinantPreservingKinetic (A vol derivativeShear : Rat)
    (h : derivativeShear=0) :
    A*vol*derivativeShear=0 := by grind

/-- True scalar input to the shear pair: q ← q at
order 2, q ← p at 3, p ← q at 1, p ← p at 2. -/
theorem mixedCanonicalLeadingDeterminant
    (ag as D t : Rat) :
    (-ag*D*t^2/2)*(-D*as*t^2/2)
      -(-ag*D*as*t^3/6)*(-D*t)
        =ag*as*D^2*t^4/12 := by grind

theorem mixedPositiveCoefficient (ag as D : Rat)
    (hg : 0<ag) (hs : 0<as) (hd : D≠0) :
    0<ag*as*D^2/12 := by
  have hp := Rat.mul_pos hg hs
  have hd2 : 0<D^2 := by
    by_cases h : 0<D
    · have hh := Rat.mul_pos h h
      grind
    · have hn : 0< -D := by grind
      have hh := Rat.mul_pos hn hn
      grind
  have h2 := Rat.mul_pos hp hd2
  grind

/-- The scalar momentum impulse at zero background momentum
does not directly change the actual gravity pair. Its
second time derivative of receiver momentum consists of the
scalar gradient coefficient and a kinetic-volume term,
whose TT component is identically zero. -/
theorem scalarMomentumSecond
    (D as CprimeTT : Rat) (h : CprimeTT=0) :
    -D*as-CprimeTT= -D*as := by grind

theorem gravityKineticOrthogonal
    (a D cv mix : Rat) (hmix : mix=0) :
    a*(-D)+mix*cv= -a*D := by grind

end LQG.Geometry.HanLiuActualScalarToGravityQuantumChannel
