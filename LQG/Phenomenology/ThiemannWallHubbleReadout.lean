import Std

/-! # The original kinetic Hubble readout on the two de Sitter channels
The actual observable is i[V,V⁻¹ΘV⁻¹]/6 before physical compression:
one does not differentiate a divergent volume expectation.  This leaf
checks its original five-band commutator and asymptotic coefficients.
The strong positive-sector intertwining and spectral limits are analytic
in tr-wall-hubble-profile.md. -/
namespace LQG.Phenomenology.TRHubbleReadout
open Lean.Grind
variable {R : Type} [Field R]

def fiveBand (cm2 cm1 c0 cp1 cp2 um2 um1 u0 up1 up2 : R) : R :=
  cm2*um2+cm1*um1+c0*u0+cp1*up1+cp2*up2

/-- [N,D], fixed positive n in the folded volume tape. The individual
real c_r are the coefficients of the true density stencil, not a
constant-coefficient assumption; boundary bands can be zero. -/
theorem commutator (n cm2 cm1 c0 cp1 cp2 um2 um1 u0 up1 up2 : R) :
  n*fiveBand cm2 cm1 c0 cp1 cp2 um2 um1 u0 up1 up2 -
    fiveBand cm2 cm1 c0 cp1 cp2 ((n-2)*um2) ((n-1)*um1) (n*u0)
      ((n+1)*up1) ((n+2)*up2)
   = 2*cm2*um2+cm1*um1-cp1*up1-2*cp2*up2 := by
  unfold fiveBand; grind

/-- Fixed-r coefficient error after the physical density sandwich.
The coefficient ratio is (2n+r)/(2 root), root=√(n(n+r)).
This identity gives the true O(n⁻²) defect rather than an O(1) band. -/
theorem coefficient_root_defect (n r root delta : R)
    (root_sq : root*root=n*(n+r))
    (actual : 2*root*delta=2*n+r-2*root) :
    (2*root)*delta*(2*n+r+2*root)=r*r := by grind

/-- Restoring the units of the volume-evaluated commutator: α=2πGγ√Δ.
H_r=(4γ√Δ)⁻¹ i[N,D] in the units ℏ=1 of the paper. -/
theorem commutator_scale (alpha piG gamma rootDelta scale : R)
    (vol : alpha=2*piG*gamma*rootDelta)
    (comm : 2*alpha*scale=piG) (nonzero : piG ≠ 0) :
    4*gamma*rootDelta*scale=1 := by grind

/-- Endpoint b_*=π/2+atanγ. sin(2b_*)=−2γ/(1+γ²),
cos(2b_*)=(γ²−1)/(1+γ²). The *derivative*, unlike the matter
density symbol at this point, is nonzero, equal to 4γ/(1+γ²). -/
theorem wall_derivative (gamma a c s : R)
    (A : a=1+gamma*gamma) (C : a*c=gamma*gamma-1)
    (S : a*s= -2*gamma) :
    a*(2*s*(a*c-gamma*gamma))=4*gamma := by grind

/-- Full two-branch hyperbolic profile, not only its wall value.
u=cosh z, v=sinh z; s,c are unshifted sine and cosine of 2b(z). -/
theorem exterior_derivative (g gamma den u v c s : R)
    (sq : g=gamma*gamma) (hyp : u*u-v*v=1)
    (D : den=1+g*u*u) (C : den*c=g*u*u-1)
    (S : den*s= -2*gamma*u) :
    den*den*(2*s*((1+g)*c-g)) = 4*gamma*u*(1+g-g*v*v) := by grind

/-- A vanishing first Hubble moment is not a flat Hubble law.
Here w is the genuine positive-frequency channel probability of the
incoming packet; for a real profile at wall time it is exactly 1/2
in the limit. -/
theorem signed_law (w h : R) :
    w*h+(1-w)*(-h)=(2*w-1)*h ∧
    w*h*h+(1-w)*(-h)*(-h)-(w*h+(1-w)*(-h))*(w*h+(1-w)*(-h))
      =4*w*(1-w)*h*h := by constructor <;> grind

end LQG.Phenomenology.TRHubbleReadout
#print axioms LQG.Phenomenology.TRHubbleReadout.commutator
#print axioms LQG.Phenomenology.TRHubbleReadout.coefficient_root_defect
#print axioms LQG.Phenomenology.TRHubbleReadout.commutator_scale
#print axioms LQG.Phenomenology.TRHubbleReadout.wall_derivative
#print axioms LQG.Phenomenology.TRHubbleReadout.exterior_derivative
#print axioms LQG.Phenomenology.TRHubbleReadout.signed_law
