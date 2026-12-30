import Std

namespace LQG.Canonical.CubicDustLTBEnergyAction

/-- v=-Rdot>0 and e=2E=v²-P. The physical shell clock primitive is
v³-3ev. This exact polynomial difference fixes its derivative and its
finite excess past a marginal surface. -/
def primitive (v e : Rat) := v*v*v-3*e*v

theorem primitiveDifference (v u e : Rat) :
    primitive (v+u) e-primitive v e =
      3*(v*v-e)*u+3*v*u*u+u*u*u := by
  unfold primitive
  grind

/-- d(v³-3ev)/dt=6M²/R³ for ANY shell energy. Unlike the marginal
case the areal velocity threshold is sqrt(1+e), not one. -/
theorem arbitraryEnergyRate (M R v e dv : Rat)
    (speed : (v*v-e)*R=2*M) (acc : dv*R*R=M) :
    3*(v*v-e)*dv*R*R*R=6*M*M := by grind

/-- If normalized future outgoing areal velocity is −u<0, the change
in the shell clock primitive from its horizon crossing has an explicit
positive term which survives arbitrarily large boundary energy. -/
theorem afterHorizon (w u e : Rat) (hm : w*w=1+e) :
    primitive (w+u) e-primitive w e=3*u+3*w*u*u+u*u*u := by
  rw [primitiveDifference]
  grind

/-- Finite-shell positive-variance remainder in the unweighted areal
measure. This is the inequality used with the MINIMUM true radial
volume weight; no regularity or monotonicity of E' is needed for it. -/
theorem twoShellCauchy (w₁ w₂ x y : Rat) (a : 0≤w₁) (b : 0≤w₂) :
    (w₁*x+w₂*y)^2 ≤ (w₁+w₂)*(w₁*x*x+w₂*y*y) := by
  have h := Rat.mul_nonneg (Rat.mul_nonneg a b)
    (show 0≤(x-y)*(x-y) by
      by_cases hx : 0≤x-y
      · exact Rat.mul_nonneg hx hx
      · have hnx : 0≤-(x-y) := by grind
        have hh := Rat.mul_nonneg hnx hnx
        grind)
  grind

/-- The counterexample keeps fixed positive compactness margin P−1
while the individually normalized outgoing areal speed tends to zero.
These are not interchangeable notions of the strength of trapping. -/
theorem nullSpeedDifference (v w P e : Rat)
    (geo : v*v=P+e) (norm : w*w=1+e) :
    (v-w)*(v+w)=P-1 := by grind

end LQG.Canonical.CubicDustLTBEnergyAction
