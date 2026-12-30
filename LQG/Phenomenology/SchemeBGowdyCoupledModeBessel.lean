import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeBGowdyCoupledModeBessel

/-! Exact source coefficient and differential energy algebra behind
the all-mode coupled log-triad clock Bessel propagation. Infinite
mode dynamics and asymptotic sums are analytic in the companion. -/

section Field
variable {R : Type} [Field R]

/-- Two original commuting quadratures are obtained by a paired
orthogonal transform, with the conjugate quadratures contributing
the ordinary free energy. -/
theorem pair_quadrature (x xp p pp : R) :
    (x+xp)^2+(x-xp)^2+(p+pp)^2+(p-pp)^2 =
      2*(x^2+xp^2+p^2+pp^2) := by grind

/-- The physical clock substitution τ=e^(2r) removes the free
kinetic exponential but keeps a real inverse-square interaction. -/
theorem clock_coefficient_product (a b m mi : R) (h:m*mi=1) :
    (a*m)*(a*m+2*b*mi) = a^2*m^2+2*a*b := by grind

theorem source_critical_balance (a b h : R)
    (hab:2*a*b=1) (hh:4*h=2*a*b) :
    4*h=1 := by grind

/-- Critical inverse-square mode is q=√τ times a Bessel order-zero
solution; this is its exact cleared-denominator derivative identity. -/
theorem bessel_product (r ri q0 q1 q2 k : R)
    (hr:r*ri=1) :
    4*r^3*(r*q2+ri*q1)-q0+(4*r^3*k^2+ri)*r*q0 =
      4*r^4*q2+4*r^2*q1+4*r^4*k^2*q0 := by grind

/-- Exact derivative of the ordinary oscillator norm with a retained
source inverse-square pair coupling, for two real quadratures. -/
theorem energy_derivative
    (u v up vp upp vpp c invx : R)
    (hu : upp= -(1+c*invx^2)*u)
    (hv : vpp= -(1+c*invx^2)*v) :
    2*(u*up+v*vp+up*upp+vp*vpp)=
      -c*invx^2*(2*(u*up+v*vp)) := by grind

theorem derivative_weighted (x xi c U Nprime : R)
    (h:x*xi=1) (hn:2*Nprime= -c*xi^2*U) :
    2*x^2*Nprime = -c*U := by grind

theorem energy_integral_constant (c endpoint : R)
    (hc:4*c=1) (he:2*endpoint=1) :
    8*c*endpoint=1 := by grind

end Field

#print axioms pair_quadrature
#print axioms clock_coefficient_product
#print axioms source_critical_balance
#print axioms bessel_product
#print axioms energy_derivative
#print axioms derivative_weighted
#print axioms energy_integral_constant
end LQG.Phenomenology.SchemeBGowdyCoupledModeBessel
