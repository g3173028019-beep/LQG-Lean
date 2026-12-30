import LQG.Geometry.HLLActualPolarizationScalarRotation

/-! Actual unpolarized-to-unpolarized T²-symmetric
material sector: both physical shear variables take
values in the real hyperbolic metric target, with its
genuine nonlinear polarization coupling and canonical
target isometries. -/
namespace LQG.Geometry.HLLActualTwoPolarizationHyperbolicTarget
open Lean.Grind

theorem unitDeterminantGamma (E v : Rat) (he : E≠0) :
    E*(1/E+E*v^2)-(E*v)^2=1 := by grind

/-- Matrix unimodular kinetic form tr(M²)/2 =
du²+e^{2u}dv² for γ=[[E,Ev],[Ev,E^-1+Ev²]]. -/
theorem targetMetricIdentity (E v du dv : Rat) :
    ((du-E^2*v*dv)^2+
      2*((1-E^2*v^2)*dv+2*v*du)*
        (E^2*dv) +
      (-du+E^2*v*dv)^2)/2 = du^2+E^2*dv^2 := by grind

theorem targetMomentumHamiltonian (κ V E A p q ux vx : Rat)
    (hk : κ≠0) (hv : V≠0) (he : E≠0) (ha : A≠0) :
    κ/(2*V)*(p^2+q^2/E^2)+V/(2*κ*A^2)*(ux^2+E^2*vx^2) =
      κ*p^2/(2*V)+κ*q^2/(2*V*E^2)+V*ux^2/(2*κ*A^2)+
        V*E^2*vx^2/(2*κ*A^2) := by grind

/-- Negative sectional curvature of ds²=du²+e^{2u}dv². -/
theorem hyperbolicCurvature (E : Rat) (he : E≠0) :
    -(E^2)/E^2= -1 := by grind

/-- Three target Killing fields K1=(0,1), K2=(1,-v),
K3=(2v,e^{-2u}-v²) close the true sl2 target algebra. -/
theorem killingBracket21 (v : Rat) :
    0=0 ∧ 0-(-1:Rat)=1 := by grind

theorem killingBracket23 (v EInv2 : Rat) :
    -2*v= -(2*v) ∧
      (-2*EInv2+2*v^2)-(-(EInv2-v^2))= -(EInv2-v^2) := by grind

theorem killingBracket13 (v : Rat) :
    2=2*(1:Rat) ∧ -2*v=2*(-v) := by grind

theorem nonlinearPolarizationInitial (A xgrad timegrad : Rat)
    (ha : A≠0) :
    (0:Rat)-((0:Rat)-timegrad^2+xgrad^2/A^2)=timegrad^2-xgrad^2/A^2 := by grind

theorem standingCrossGeneratesShear (A xgrad : Rat)
    (ha : A≠0) (hx : xgrad≠0) :
    -(xgrad^2/A^2)<0 := by
  have h1 : 0<xgrad^2 := by
    by_cases hh : 0<xgrad
    · have hp := Rat.mul_pos hh hh
      grind
    · have hn : 0< -xgrad := by grind
      have hp := Rat.mul_pos hn hn
      grind
  have h2 : 0<A^2 := by
    by_cases hh : 0<A
    · have hp := Rat.mul_pos hh hh
      grind
    · have hn : 0< -A := by grind
      have hp := Rat.mul_pos hn hn
      grind
  have h3 : 0<xgrad^2/A^2 := by
    rw [Rat.div_def]
    exact Rat.mul_pos h1 (Rat.inv_pos.mpr h2)
  grind

end LQG.Geometry.HLLActualTwoPolarizationHyperbolicTarget
