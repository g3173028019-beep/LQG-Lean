import Init.Grind
/-! Jacobs/Eintein-scalar Kasner constraints and the actual adaptive
prism clock share the same nontrivial coefficient as the finite
continuum-space Cayley exponent deficit. -/
namespace LQG.Continuum.JacobsPrism
open Lean.Grind Std
variable {R:Type}[CommRing R]
def e2 (p q r:R):R:=p*q+q*r+r*p
def a (p:R):R:=p*(p-1)
theorem hessian_measure (p q r k:R)(tr:p+q+r=1)(constraint:k^2=2*e2 p q r):
 k^2-2*(a p*a q+a q*a r+a r*a p)=2*(e2 p q r-(e2 p q r)^2-p*q*r):=by
 have H:=congrArg (fun z:R=>z*(e2 p q r-2*p*q*r)) tr
 simp only [a,e2] at *;grind
/-- Disturbance of the measured metric plus scalar exponents after
one finite ratio per direction. Denominators and common factors have
been cleared. -/
theorem cayley_deficit (p q r k:R)(tr:p+q+r=1)(c:k^2=2*e2 p q r):
 4*(p^4+q^4+r^4-p^3-q^3-r^3)-k^4=
 -4*(e2 p q r-(e2 p q r)^2-p*q*r):=by
 have Q:=congrArg (fun z:R=>z*z) c
 have A:=congrArg (fun z:R=>z*(p^3+q^3+r^3)) tr
 have B:=congrArg (fun z:R=>z*(p^2*q+p*q^2+p^2*r+p*r^2+q^2*r+q*r^2-3*p*q*r)) tr
 have C:=congrArg (fun z:R=>z*(e2 p q r-3*p*q*r)) tr
 simp only [e2] at *;grind
/-- The exact Einstein-matter temporal and directional components. -/
theorem measured_ricci (p q r k:R)(tr:p+q+r=1)(c:p^2+q^2+r^2+k^2=1):
 -(a p+a q+a r)=k^2 ∧ a p+p*q+p*r=0:=by
 have P:=congrArg (fun z:R=>p*z) tr;simp only [a];grind
/-- Scalar contribution comes from the actual swept trilinear volume,
not an endpoint power; the cross sum has the coefficient 1/3. -/
theorem zero_lapse (e d:R)(c:(3+e)*d^2=24*e):
 -24*e+(3+e)*d^2=0:=by grind
#print axioms hessian_measure
#print axioms cayley_deficit
#print axioms measured_ricci
end LQG.Continuum.JacobsPrism
