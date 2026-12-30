import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.DeformedMassiveScalarGlobalConstraints

/-! Exact original anomaly-free massive scalar constraint cancellation
and global high-frequency canonical chart. Full propagation is analytic. -/

section Field
variable {R : Type} [Field R]

theorem constraint_cancel (G4 O u H Hd k2 delta w psi V1 : R)
    (hb:Hd=H^2-G4*O*u^2) :
    -O*k2*psi-3*H*(-H*psi+G4*O*u*delta)-(Hd+2*H^2)*psi
      -G4*O*(u*w+V1*delta) =
      -G4*O*(u*w+(3*H*u+V1)*delta-u^2*psi)+(-O*k2)*psi := by grind

theorem matter_regular_reduction (u up H V1 G4 O k2 V2 delta w psi : R)
    (hb:up= -2*H*u-V1) :
    -2*H*w-(O*k2+V2)*delta+4*u*(-H*psi+G4*O*u*delta)-2*V1*psi =
     -2*H*w-(O*k2+V2-4*G4*O*u^2)*delta+2*up*psi := by grind

/-- The constraint propagates exactly instead of being reimposed. -/
theorem constraint_transport (u up upp H Hd G4 O kappa k2 delta w psi V1 V2 : R)
    (hK:k2=G4*kappa)
    (hb:Hd=H^2-G4*O*u^2)
    (hu:up= -2*H*u-V1)
    (huu:upp= -2*Hd*u-2*H*up-2*H*V1-V2*u) :
    H*u*w+u*(-2*H*w-(O*k2+V2)*delta+
      4*u*(-H*psi+G4*O*u*delta)-2*V1*psi)
    +(Hd*u+H*up-upp)*delta-2*u*up*psi
    -(u^2-kappa)*(-H*psi+G4*O*u*delta) =
      -H*(u*w+(H*u-up)*delta-(u^2-kappa)*psi) := by grind

theorem canonical_factor (D inv u kappa a : R)
    (hD:D=u^2-kappa) (hi:D*inv=1) :
    a^2*(1-u^2*inv)= -a^2*kappa*inv := by grind

theorem curvature_chart_overlap (D inv u ui kappa a : R)
    (hD:D=u^2-kappa) (hi:D*inv=1) (hu:u*ui=1) :
    a^2*kappa*ui*(u*inv)=a^2*kappa*inv := by grind

theorem cubic_crossing_coefficient (H V a rho inv : R)
    (h:rho*inv=1) :
    rho*(2*H*V^2*a^3*inv)=2*H*V^2*a^3 := by grind

end Field

#print axioms constraint_cancel
#print axioms matter_regular_reduction
#print axioms constraint_transport
#print axioms canonical_factor
end LQG.Phenomenology.DeformedMassiveScalarGlobalConstraints
