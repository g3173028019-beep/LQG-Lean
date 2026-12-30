import Std

/-! Finite algebra of the actual massless scalar longitudinal
constraint regularization and physical curvature continuation in
Omega-deformed LQC. -/
namespace LQG.Phenomenology.DeformedScalarConstraintRegularity
open Std Lean.Grind

theorem hamiltonian_constraint_cancellation (H Hp O k2 : Rat)
    (D : Rat) (hD : D=H*H-Hp) :
    -O*k2-Hp+H*H=D-O*k2 := by grind

theorem curvature_constraint_cancellation (H Hp D P S k O : Rat)
    (hD : D=H*H-Hp) :
    D*P+(Hp+2*H*H)*(P+H*S)+H*(-O*k*S-3*H*P-(Hp+2*H*H)*S)
      = -H*O*k*S := by grind

theorem matter_equation_cancellation (D Hp H G O u C k2 : Rat)
    (hD : D=H*H-Hp)
    (hC : 4*G*O*u*C=D-O*k2) :
    4*G*O*u*C-3*Hp+O*k2-4*D+3*H*H=0 := by grind

theorem dual_chart_determinant (L k O ik : Rat)
    (hk : k*ik=1) :
    (-L*ik)*(-L*ik)-ik*(-k*O+L*L*ik)=O := by grind

theorem normalized_scalar_growth_trace (H : Rat) :
    (-H)+(-3*H)= -4*H ∧ (H+(-H))=0 := by grind

end LQG.Phenomenology.DeformedScalarConstraintRegularity
#print axioms LQG.Phenomenology.DeformedScalarConstraintRegularity.curvature_constraint_cancellation
