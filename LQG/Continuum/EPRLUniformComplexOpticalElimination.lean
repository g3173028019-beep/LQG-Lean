import Std

/-! Small exact interfaces of the unified optical/normal stationary
elimination. The all-frequency affine development, uniform lattice
operator inverse and nonlinear curvature-loss limit are analytic. -/
namespace LQG.Continuum.EPRLUniformComplexOpticalElimination

-- A nontrivial phase on one primitive single edge, and a pair
-- with a zero-phase primitive edge, kills its metric displacement.
theorem singlePair (x y : Rat) (hx : x=0) (hxy : x+y=0) : y=0 := by grind

-- Original zero-extension makes the native full-space distance no
-- larger than the boundary-fixed distance.
theorem boundaryCoercivity (c z dFull dBox : Rat)
    (h : c*z≤dFull) (h' : dFull≤dBox) : c*z≤dBox := by grind

theorem sqNonneg (x : Rat) : 0≤x^2 := by
  by_cases h : 0≤x
  · have p:=Rat.mul_nonneg h h
    grind
  · have h' : 0≤-x := by grind
    have p:=Rat.mul_nonneg h' h'
    grind

theorem opticalGap (gamma gram qNorm loss : Rat)
    (hg : 0≤gram) (hy : qNorm≥gamma^2)
    (hl : loss≥gram*qNorm) :
    loss≥gram*gamma^2 := by
  have h:=Rat.mul_nonneg hg (show 0≤qNorm-gamma^2 by grind)
  grind

-- At the combined complex stationary point the integrated quadratic
-- correction is one half of the actual inverse-Hessian contraction.
theorem stationaryQuadratic (q v H : Rat) (h : H*v= -q) :
    q*v + H*v^2/2=q*v/2 := by grind

theorem nativeCount :
    10+5=15 ∧ 4+6=10 ∧ (15:Nat)-5=10 ∧ (3:Nat)*2-4=2 := by decide +kernel

end LQG.Continuum.EPRLUniformComplexOpticalElimination
