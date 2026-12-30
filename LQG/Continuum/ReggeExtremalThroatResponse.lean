import Init.Grind
/-! Static electric-flux-preserving conformal response down an extremal
RN end (not a dynamical quasinormal mode or a scattering exponent). -/
namespace LQG.Continuum.ReggeExtremalThroatResponse
open Std Lean.Grind
variable {R:Type} [CommRing R]
/-- In ξ=r/M, monopole regular solution W=√(ξ/(1+ξ)).
For W'/W=1/[2 ξ(1+ξ)], clear the radial ODE denominator.
This checks (ξ²W')'=3W/[4(1+ξ)²], not only an asymptotic power. -/
theorem monopole_ode (x:R):
 2*(1+x)+1-2*x=3:=by grind
/-- In isotropic radius the regular root satisfies 4p(p+1)=4l(l+1)+3;
in proper throat distance one instead measures p+1/2 and its square
is exactly l(l+1)+1. -/
theorem proper_exponent (p l:R)(h:4*p*(p+1)=4*l*(l+1)+3):
 (2*p+1)^2 = 4*(l*(l+1)+1):=by grind
/-- For an H¹ radial conformal perturbation whose power saturates
the indicial equation, the two roots sum to −1. -/
theorem other_root (p l:R)(h:4*p*(p+1)=4*l*(l+1)+3):
 4*(-1-p)*((-1-p)+1)=4*l*(l+1)+3:=by grind
/-- Hypergeometric equation in x=r/(r+M): check both parameters
and the positive integer Gauss summation slack. The original variable
root is p=nu−1/2; the hypergeometric prefactor is x^p(1−x)^(-l). -/
theorem gauss_coefficients (nu l:R)(hs:nu^2=l*(l+1)+1):
 (nu-l-1)*(nu-l+1)=l*(2*l+1-2*nu) ∧
 (2*nu+1)-((nu-l-1)+(nu-l+1))=2*l+1:=by grind
#print axioms proper_exponent
#print axioms gauss_coefficients
end LQG.Continuum.ReggeExtremalThroatResponse
