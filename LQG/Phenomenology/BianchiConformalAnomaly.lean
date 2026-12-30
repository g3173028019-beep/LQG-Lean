import Std
/-! Exact finite coefficients for the integrated anisotropic Weyl
anomaly of the actual Bianchi-I bounce. The spacetime curvature and
Hadamard-anomaly integration are analytic in the paired note. -/
namespace LQG.Phenomenology.BianchiConformalAnomaly
open Std Lean.Grind

theorem linear_electric_numerator (x:Rat) :
    -3*x*(x*x+4)+x*(x*x+2)= -2*x*(x*x+5) := by grind

theorem electric_square_polynomial (x:Rat) :
    x*x*(x*x+5)^2=x^6+10*x^4+25*x*x := by grind

theorem exact_integral_arithmetic :
    (2/7:Rat)+10*(4/35)+25*(16/105)=110/21 ∧
    (8/81:Rat)*(110/21)=880/1701 := by decide +kernel

theorem euclidean_sum_pos (d₁ d₂ d₃:Rat) :
    0≤d₁*d₁+d₂*d₂+d₃*d₃ := by
  have h₁:=OrderedRing.sq_nonneg (a:=d₁)
  have h₂:=OrderedRing.sq_nonneg (a:=d₂)
  have h₃:=OrderedRing.sq_nonneg (a:=d₃)
  grind

theorem finite_euler_derivative (h₁ h₂ h₃ d₁ d₂ d₃:Rat) :
    (h₁+h₂+h₃)*h₁*h₂*h₃+d₁*h₂*h₃+h₁*d₂*h₃+h₁*h₂*d₃ =
    (d₁+h₁*h₁)*h₂*h₃+h₁*(d₂+h₂*h₂)*h₃+
      h₁*h₂*(d₃+h₃*h₃) := by grind

end LQG.Phenomenology.BianchiConformalAnomaly
#print axioms LQG.Phenomenology.BianchiConformalAnomaly.exact_integral_arithmetic
