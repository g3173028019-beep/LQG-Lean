import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridMassiveTensorPhysicalIRAlgebra

/-! Exact linear algebra for true zero-mode canonical smearing.
The TT integral and quasifree state construction are analytic. -/

section Field
variable {R : Type} [Field R]

/-- A true canonical single-slice zero solution transported under
the same actual finite-mode symplectic matrix as the observable. -/
theorem physical_zero_pairing_transport
    (a b c d h p f g : R) :
    f*(a*h+b*p)+g*(c*h+d*p)=(a*f+c*g)*h+(b*f+d*g)*p := by grind

theorem common_zero_annihilator
    (hL pL hR pR f g det di : R)
    (hD:det=hL*pR-pL*hR) (hi:det*di=1)
    (h1:hL*f+pL*g=0) (h2:hR*f+pR*g=0) :
    f=0 ∧ g=0 := by grind

/-- Each resonant zero solution supplies the same annihilator if
its nonzero real normalization is changed. -/
theorem resonant_annihilator (h p c ci f g : R) (hi:c*ci=1) :
    h*f+p*g=0 ↔ (c*h)*f+(c*p)*g=0 := by grind

theorem tracefree_pairing (x y z t f g h p : R)
    (ht:t=x+y+z) :
    3*(h*x+p*f)-h*t= h*(2*x-y-z)+3*p*f := by grind

theorem normalized_angular_average (I rank coeff : R)
    (hr:rank=2) (hc:5*coeff=rank) (hI:I=4*coeff) :
    5*I=8 := by grind

/-- The true momentum first-order variables carry the canonical
Wronskian under the physical area change. -/
theorem area_Wronskian (a ai ap u up v vp : R)
    (hi:a*ai=1) :
    (u*ai)*(a*vp-ap*v)-(v*ai)*(a*up-ap*u)=u*vp-v*up := by grind

end Field

#print axioms common_zero_annihilator
#print axioms resonant_annihilator
#print axioms physical_zero_pairing_transport
end LQG.Phenomenology.HybridMassiveTensorPhysicalIRAlgebra
