import Init.Grind
/-! Ordinary charged compact directions lower the actual stationary
one-plane field, although it minimizes the Abelian sector. Audit the
Lie bracket and complete quartic energy change, not just its sign. -/
namespace LQG.Continuum.MagneticInstability
open Lean.Grind Std
variable {R:Type}[CommRing R]
/-- The 11-entry of the SU₂ bracket is −2i |ψ|² for the circular
polarization u=ψ, v=−iψ. Here the real coordinate pair is (x,y). -/
theorem color_orientation (x y:R):
 2*(x*(-x)-y*y)= -2*(x^2+y^2):=by grind
/-- Twice the exact continuum action difference in the measured lane. -/
theorem nonlinear_gain (B e w:R):B^2-(B-2*e^2*w)^2=4*B*e^2*w-4*e^4*w^2:=by grind
/-- Gain at the true optimum e²=B I₂/(2 I₄), in cleared units. -/
theorem optimum (B r I J:R)(h:2*r*J=B*I):
 2*J*(2*B*r*I-2*r^2*J)=B^2*I^2:=by
 have A:=congrArg (fun x:R=>x*x) h
 have C:=congrArg (fun x:R=>x*(B*I)) h;grind
/-- Quadratic form divided by vector norm 2I₂ is the negative
charged Rayleigh value −2B, not a negative gauge direction. -/
theorem rayleigh (B I:R):(-2*B)*(2*I)= -4*B*I:=by grind
#print axioms nonlinear_gain
#print axioms optimum
end LQG.Continuum.MagneticInstability
