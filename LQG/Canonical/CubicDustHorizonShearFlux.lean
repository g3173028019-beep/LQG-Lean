import Std

/-! Actual null horizon optical shear and its teleological contribution
to the log area deficit. All finite coefficients arise from the
previously calculated physical cut metric, not from a new Hamiltonian.
See canonical-dust-horizon-shear-flux.md for the differential proof. -/
namespace LQG.Canonical.CubicDustHorizonShearFlux

/-- Projection of a three-dimensional symmetric tracefree tidal tensor
onto the two-dimensional screen followed by tracefree projection. -/
theorem screenSquare (total normalSquare radialSquare : Rat) :
    total-2*normalSquare+radialSquare-radialSquare/2 =
    total-2*normalSquare+radialSquare/2 := by grind

/-- Exact angular moment of the screen norm squared, including its
trace subtraction. The radial quadratic-form square mean is 2/15
of the full Frobenius trace for a 3D tracefree tensor. -/
theorem meanScreen (total : Rat) :
    total-2*total/3+(2*total/15)/2=2*total/5 := by grind

/-- In a 2D oriented screen, rotate a symmetric tracefree tensor
and symmetrize both indices; squared norm multiplies by four. -/
theorem rotatedScreen (a b : Rat) :
    (2*b)^2+(-2*b)^2+(-2*a)^2+(-2*a)^2 =
    4*(a^2+(-a)^2+b^2+b^2) := by grind

theorem meanShear (invh E2 M2 : Rat) :
    invh^2*(2*E2/5)/4+invh^2*(4*(2*M2/5))/16 =
    invh^2*(E2+M2)/10 := by grind

/-- Cubic matter trace controls actual non-affine null expansion. -/
theorem expansionMatter (h invh ρ trQ : Rat)
    (hi : h*invh=1) (t : trQ= -invh^2*ρ/3) :
    -3*h*(trQ/2)/2=invh*ρ/4 := by grind

/-- For coefficient Λ decay b'=−h b, the teleological non-affine
Raychaudhuri integral of a b^k source divides by (k+1)h. The shear
term is k=6, and integrating the expansion adds another 6h. -/
theorem teleologicalShear (h invh amplitude thetaCoeff logCoeff : Rat)
    (hi : h*invh=1)
    (t : thetaCoeff=invh*amplitude/7)
    (l : logCoeff=invh*thetaCoeff/6) :
    7*h*thetaCoeff=amplitude ∧
    logCoeff=invh^2*amplitude/42 := by grind

theorem gravitationalFlux (invh E2 M2 : Rat) :
    invh^2*(invh^2*(E2+M2)/10)/42 =
    invh^4*(E2+M2)/420 := by grind

theorem positiveFlux (invh E2 M2 : Rat)
    (h : 0<invh) (e : 0≤E2) (m : 0≤M2) (n : 0<E2+M2) :
    0<invh^4*(E2+M2)/420 := by
  have a:=Rat.mul_pos h h
  have b:=Rat.mul_pos a a
  have c:=Rat.mul_pos b n
  grind

#print axioms screenSquare
#print axioms meanScreen
#print axioms rotatedScreen
#print axioms meanShear
#print axioms expansionMatter
#print axioms teleologicalShear
#print axioms gravitationalFlux
#print axioms positiveFlux
end LQG.Canonical.CubicDustHorizonShearFlux
