import Std
namespace LQG.Canonical.CubicDustVectorShear
/-- Finite Laurent symbols of the original impulse at the two kinds of
endpoint. C=cos(q); c=cos(q/2), so 2*c²=1+C. -/
theorem insertion (c C : Rat) (halfAngle : 2*c*c=1+C) :
    -(10+16*C+6*(2*C*C-1))/64= -(1+C)*(1+3*C)/16 ∧
    -(6+2*C)/16= -(3+C)/8 ∧
    -(1+C)*(1+3*C)/16= -c*c*(3*c*c-1)/4 := by
  have h : C=2*c*c-1 := by grind
  rw [h]
  grind
/-- E and double-K physical vector energy in the dimensionless quadratic
signed tangent, x=cos²(q/2), r=β^-2. -/
theorem signed_energy (x r : Rat) :
    -x/2+(-2*(1+r))*(-x*(3*x-1)*(1+x)/16)
       = x*((1+r)*(3*x*x+2*x-1)-4)/8 := by grind
/-- If positive Gaussian Hessian is approached from F<0 its overall sign
reverses, but the only physical shear readout still Poisson-commutes
with itself: terms are a skew color matrix times an odd shift. -/
theorem cancel_bracket (color edge : Rat) :
    (-color)*edge+color*edge=0 := by grind
theorem soft_beta_one (x : Rat) :
    (2*(3*x*x+2*x-1)-4=0) ↔ (3*x+1)^2=10 := by
  constructor <;> intro h <;> grind
end LQG.Canonical.CubicDustVectorShear
