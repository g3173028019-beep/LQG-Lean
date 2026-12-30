import Init.Grind
/-! Frozen symplectic impedance and ultraviolet mismatch for the actual
Regge metric Hessian, not a claim about a spin-foam amplitude. -/
namespace LQG.Continuum.ReggeKasnerFock
theorem matched_angle (x b : Rat) :
 (1-x*b/2)^2 + x*b-(x*b/2)^2=1 := by grind
theorem cleared_eigenvector (x b w : Rat) (hz : x*w^2=b-x*b^2/4) :
 (b/2)*(1-x*b/2)-x*w^2= -b/2 ∧
 (b/2)*(x*w)+w*(1-x*b/2)=w := by grind
theorem flat_nyquist_eigenphase :
 (1:Rat)-(3/5)*(12/5)/2=7/25 ∧ (3/5)*(8/5:Rat)=24/25 ∧
 (7/25:Rat)^2+(24/25:Rat)^2=1 ∧ ((4/5:Rat)+(5/4:Rat)-2)/4=1/80 := by decide +kernel
theorem boundary_telescope (z w f : Rat) : f*(w-z) = f*w-f*z := by grind
#print axioms cleared_eigenvector
#print axioms flat_nyquist_eigenphase
end LQG.Continuum.ReggeKasnerFock
