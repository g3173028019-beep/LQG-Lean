import Std.Tactic

/-! Exact finite-cap inverse and electromagnetic share of the
rotation charge on a dyonic Kerr--Newman horizon. -/
namespace LQG.Kinematics.KS.DyonHorizonCap
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Electric/magnetic duality separates the odd rotational
response from the even monopole-area term without a monopole gauge. -/
theorem duality_cancel (q p even odd : R) :
    q*(p*even+q*odd)-p*(q*even-p*odd)=(q^2+p^2)*odd := by grind

/-- Strict increase in signed x=a/r of the finite cap response:
both denominators and the remaining factor are positive for |x|<1. -/
theorem cap_injective_num (u x y : R) :
    (1-u^2)*(x*(1+y^2*u^2)-y*(1+x^2*u^2))=
      (1-u^2)*(x-y)*(1-u^2*x*y) := by grind

theorem electric_cap_num (u x : R) :
    1+x^2*u^2-u*(1+x^2)=(1-u)*(1-x^2*u) := by grind

/-- Area and normalized charge Q² fix the extremality margin once
x is measured. j2 denotes twice the geometric total angular momentum. -/
theorem extremality_gap (b s x j2 : R) (h : j2=x*(b+s)) :
    b^2-j2^2-s^2=(b+s)*(b-s-x^2*(b+s)) := by grind

/-- Derivative numerator of the odd primitive giving the actual
normal electric flux density on an arbitrary latitude. -/
theorem charge_primitive (u x : R) :
    (1+x^2*u^2)-u*(2*x^2*u)=1-x^2*u^2 := by grind

/-- Integrating the Maxwell angular momentum by parts: these are
the unreduced numerator cancellations in the rational integrand. -/
theorem torque_by_parts (u x : R) :
    (-2*u)*(1+x^2*u^2)-(1-u^2)*(2*x^2*u)= -2*u*(1+x^2) := by grind
end LQG.Kinematics.KS.DyonHorizonCap
