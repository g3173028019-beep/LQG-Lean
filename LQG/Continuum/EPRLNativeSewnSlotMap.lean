import LQG.Continuum.EPRLNativeSewnEdgeStars
import LQG.Continuum.EPRLNativeSewnLoss
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse EPRLFixedAreaComplement Matrix
open scoped Matrix BigOperators ComplexConjugate
/-- Exact actual shared-tetrahedron gluing after translating each
physical rod to its own basepoint; no duplicate global metric mode. -/
theorem actual_sewn_bloch_rods (q:Torus) (x:RodInc→ℂ)
    (seam:∀ i j t u,sharedRod i j t u→
      normalizedRod q x i=normalizedRod q x j) :
    ∃ y:RodType→ℂ,x=localRodArray q y := by
  obtain ⟨y,hy⟩:=actual_sewn_rod_array (normalizedRod q x) seam
  refine ⟨y,?_⟩
  funext i
  unfold localRodArray
  rw [←hy i]
  unfold normalizedRod
  field_simp [basePhase_ne_zero q _]

#print axioms actual_sewn_bloch_rods
end
end LQG.Continuum.EPRLNativeSewnIncidence
