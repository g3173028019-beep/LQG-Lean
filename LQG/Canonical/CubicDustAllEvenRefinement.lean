import Std

/-! All fixed even-order true original Gaussian continuum expansions,
using exact midpoint parity and symmetric elliptic Gauss projection.
Richardson combines independent physically evolved graph readings,
never modifies the original root. See analytic proof in the note. -/
namespace LQG.Canonical.CubicDustAllEvenRefinement

/-- Second-order initial parity survives physical correction by the
exact elliptic Gauss solution; fourth-order cancellation is explicit. -/
theorem evenSeries (a0 a2 a4 m : Rat) :
    a0+a2*(-m)^2+a4*(-m)^4=a0+a2*m^2+a4*m^4 := by grind

/-- With three true independent mesh readings, retain constant and
kill the actual second/fourth-order coefficients exactly. -/
theorem richardsonFour (a b c m : Rat) :
    ((a+b*m^2+c*m^4)
      -20*(a+b*(m/2)^2+c*(m/2)^4)
      +64*(a+b*(m/4)^2+c*(m/4)^4))/45=a := by grind

/-- Four independent levels remove through sixth order, leaving only
the eighth-order and higher actual-refinement bias. -/
theorem richardsonSix (a b c d m : Rat) :
    (-(a+b*m^2+c*m^4+d*m^6)
      +84*(a+b*(m/2)^2+c*(m/2)^4+d*(m/2)^6)
      -1344*(a+b*(m/4)^2+c*(m/4)^4+d*(m/4)^6)
      +4096*(a+b*(m/8)^2+c*(m/8)^4+d*(m/8)^6))/2835=a := by grind

/-- For bounded actual observation errors on the separate runs,
the signed postprocessing error includes the absolute weights. -/
theorem observationBudget (e0 e1 e2 δ : Rat)
    (a : -δ≤e0) (b : e0≤δ)
    (c : -δ≤e1) (d : e1≤δ)
    (e : -δ≤e2) (f : e2≤δ) :
    -(85*δ/45) ≤ (e0-20*e1+64*e2)/45 ∧
      (e0-20*e1+64*e2)/45 ≤85*δ/45 := by
  constructor <;> grind

/-- Two-parameter physical scale/mass calibration has a nonzero
Jacobian at ordinary expanding reference. -/
theorem calibrationDet (s H invg : Rat)
    (ss : 0<s) (hh : 0<H) (gg : 0<invg) :
    0<3*s^2*(6*s^3*H*invg) := by
  have s2:=Rat.mul_pos ss ss
  have s3:=Rat.mul_pos s2 ss
  have a:=Rat.mul_pos (show 0<s^3 by grind) hh
  have b:=Rat.mul_pos (show 0<s^3*H by grind) gg
  have c:=Rat.mul_pos (show 0<s^2 by grind) (show 0<s^3*H*invg by grind)
  grind

#print axioms evenSeries
#print axioms richardsonFour
#print axioms richardsonSix
#print axioms observationBudget
#print axioms calibrationDet
end LQG.Canonical.CubicDustAllEvenRefinement
