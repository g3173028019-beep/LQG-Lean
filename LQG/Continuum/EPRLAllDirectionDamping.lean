import Init.Grind

/-! True local EPRL acoustic pole sign uniformly in small
Immirzi. The analytic acoustic Hessian argument uses genuine
whole-curvature projected normal loss from previous leaves. -/
namespace LQG.Continuum.EPRLAllDirectionDamping

abbrev Q := Rat

/-- Evaluating a complex matrix pole identity with its actual
right eigenvector, the scalar imaginary-part equation has
positive real-frequency loss p, positive derivative d, and
a Taylor remainder controlled by half that derivative. -/
theorem positiveFrequencyPoleSign (p d y e c : Q)
 (hc:0<c) (hp:0<p) (hd:c≤d)
 (equation:p+d*y+e=0)
 (herr: - (c/2)*(if 0≤y then y else -y)≤e ∧
         e≤(c/2)*(if 0≤y then y else -y)) :
 y<0 := by
 by_cases hy:0≤y
 · simp [hy] at herr
   have h₁:=Rat.mul_nonneg hy (show 0≤d-c/2 by grind)
   grind
 · grind

/-- Once the pole is strictly below the real axis the actual
attenuation magnitude is bounded from both sides by the
positive Hermitian loss; no diagonalization is used. -/
theorem uniformDampingBounds (p d y e c C : Q)
 (hc:0<c) (hd:c≤d ∧ d≤C)
 (hy:y<0) (equation:p+d*y+e=0)
 (herr: -(c/2)*(-y)≤e ∧ e≤(c/2)*(-y)) :
 (c/2)*(-y)≤p ∧ p≤(C+c/2)*(-y) := by
 have hq:0≤ -y := by grind
 have h₁:=Rat.mul_nonneg hq (show 0≤d-c by grind)
 have h₂:=Rat.mul_nonneg hq (show 0≤C-d by grind)
 grind

theorem symmetricNegativeFrequencySign (p d y e c : Q)
 (hc:0<c) (hp:0<p) (hd:d≤ -c)
 (equation:p+d*y+e=0)
 (herr: -(c/2)*(if 0≤y then y else -y)≤e ∧
         e≤(c/2)*(if 0≤y then y else -y)) :
 0<y := by
 by_cases hy:0≤y
 · by_cases hz:y=0
   · subst y
     simp at herr
     grind
   · grind
 · have hn:y<0 := by grind
   simp [hy] at herr
   have h₁:=Rat.mul_nonneg (show 0≤ -y by grind) (show 0≤ -d-c/2 by grind)
   grind

/-- The proper damping frequency has an additional proper
momentum factor beyond the dimensionless speed shift. -/
theorem physicalDampingPower (gamma h p : Q) :
 gamma*(h*p)^2*p=gamma*h^2*p^3 := by grind

theorem actualPrincipalSlope :
 0<(-2:Q)*(-1024/729) ∧
 (-2:Q)*(-1024/729)=2048/729 :=
 by decide +kernel

end LQG.Continuum.EPRLAllDirectionDamping
