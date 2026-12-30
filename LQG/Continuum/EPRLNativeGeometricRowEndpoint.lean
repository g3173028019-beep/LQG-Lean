import LQG.Continuum.EPRLNativeGeometricPhaseRows
import LQG.Continuum.EPRLNativeMetricForwardSewing

namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse Matrix Complex
open scoped Matrix BigOperators Matrix.Norms.Operator

/-- Original full sewn geometric row from its actual physical local
signed wedge-gradient and the common coherent endpoint phases, plus
the actual two-sided shape mixed-gradient identity. All translation,
phase, matrix, and incidence steps are deductions on the concrete
native physical chart. -/
theorem actual_geometric_row_from_physical_rows
    (gamma:ℝ)(q:Torus)(x:Rods)(Q:Fin 24→LocalQ)
    (hSpin:∀ r:Fin 40,∃ φ:PhaseKey→ℂ,
      ∀ f i,globalSlot f (.inl i)=.inr (.inl r)→
      (Q f*ᵥnativeLocalMetric concreteNativeShape f (opticalLocalRods q x f)) (.inl i)/
        basePhase q (triBase (triInc f i))=
        (Complex.I*(gamma:ℂ))*(2*(hingeArea r:ℂ)*(729/4096))*
        (∑ j:Fin 10,(localWedgeCoeff f i j:ℂ)*opticalLocalRods q x f j/basePhase q (triBase (triInc f i)))+
        (φ (phaseKey f i true)-φ (phaseKey f i false)))
    (hShape:∀ t k,localShapeRow q x Q (tetSideA t) k+localShapeRow q x Q (tetSideB t) k=0):
    restrict (sewnHessian q Q*ᵥnativePhysicalMetric q 0 x)=
      (Complex.I*(gamma:ℂ))•actualSource q x:=by
  have hLocal(f:Fin 24):pullback q f*ᵥnativePhysicalMetric q 0 x=
    nativeLocalMetric concreteNativeShape f (opticalLocalRods q x f):=
      actual_optical_forward_pullback q x f
  funext s
  cases s with
  | inl r=>
    obtain ⟨φ,hφ⟩:=hSpin r
    exact actual_sewn_spin_with_phase gamma q x Q hLocal r φ hφ
  | inr j=>
    rcases j with ⟨t,k⟩
    simpa [actualSource,Pi.smul_apply,smul_eq_mul] using actual_sewn_shape_pair q x Q hLocal t k (hShape t k)

#print axioms actual_geometric_row_from_physical_rows
end
end LQG.Continuum.EPRLNativeSewnIncidence
