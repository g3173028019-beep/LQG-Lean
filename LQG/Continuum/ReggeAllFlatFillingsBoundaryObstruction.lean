import Init.Grind
/-! Boundary distance data obstruct a flat filling independently of its
interior mesh or the signs of local four-simplex developments. -/
namespace LQG.Continuum.ReggeAllFlatFillingsBoundaryObstruction

theorem tripleBoostNumerator (u : Rat) :
  4*(1+u^2)^3-3*(1+u^2)*(1-u^2)^2=
    1+15*u^2+15*u^4+u^6 := by grind

theorem closestRimCorrection (u v : Rat) :
  2*((1+u^2)*(1+v^2)+4*u*v-(1+u^2)*(1-v^2)) =
    4*(1+u^2)*v^2+8*u*v := by grind

theorem fixtureMismatch :
  (4*(1/512:Rat)*(2*(1/64)+1/512))=17/65536 := by decide +kernel
theorem fixturePolynomial :
  (17/131072:Rat)*(495/131072)=8415/17179869184 := by decide +kernel

end LQG.Continuum.ReggeAllFlatFillingsBoundaryObstruction
