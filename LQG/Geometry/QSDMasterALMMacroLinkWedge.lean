/- Macroscopic optional link with exact total-germ representation,
   and true spin-l transverse cross covariance. Finite tensor
   coefficients; graph and physical regular limits in analytic note. -/
namespace LQG.Geometry.QSDMasterALMMacroLinkWedge
open Lean.Grind
variable {R : Type} [CommRing R]

/-- j⊗l projected back to total j: 2 J_old·S = -C_l,
    and 2 J_total·S = C_l. -/
theorem coupledTotalCasimir (J S D : R) (h : J+S+2*D=J) :
 2*(S+D)=S := by grind

/-- Twice transverse plus longitudinal equals the Casimir
    (all tensor coefficients multiplied by eight). -/
theorem transverseMomentCleared (a : R) :
 2*(4*a*a-a*a*a*a)+2*a*a*a*a=8*a*a := by grind

/-- Quadratic cross coefficient, in cleared units. -/
theorem angularCrossCleared (a z : R) :
 8*a*a-((4*a*a-a*a*a*a)+(3*a*a*a*a-4*a*a)*z)
 = 4*a*a+a*a*a*a+(4*a*a-3*a*a*a*a)*z := by grind

/-- At the minimal total spin k in k⊗2k, the highest-weight
    coefficient ratio squared is (2k-r)/(4k-r)≤1/2. -/
theorem extremeCGRatio (k r : Nat) (h : r ≤ 2*k) :
 2*(2*k-r) ≤ 4*k-r := by omega

#print axioms coupledTotalCasimir
#print axioms transverseMomentCleared
#print axioms angularCrossCleared
end LQG.Geometry.QSDMasterALMMacroLinkWedge

#print axioms LQG.Geometry.QSDMasterALMMacroLinkWedge.extremeCGRatio
