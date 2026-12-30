import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeAGowdyFluxThresholdRigging

/-! Finite algebra of the exact transverse-clock flux normalization in
scheme A. Spectral measures and all-mode rigging are analytic. -/

section Field
variable {R : Type} [Field R]

/-- This is the source's exact C=K_S+D²/(2γ²) decomposition. -/
theorem transverse_split (s d gammaInv : R) :
    -(2*gammaInv^2)*((s+d)/2)*((s-d)/2) =
      (gammaInv^2/2)*(d^2-s^2) := by grind

theorem flux_coarea (d gamma gammaInv : R)
    (h : gamma*gammaInv=1) :
    (d*gammaInv^2)*gamma^2=d := by grind

theorem energy_coordinate (d gammaInv y : R)
    (htwo : (2:R)≠0) (h : y=(d^2*gammaInv^2)/2) :
    d^2*gammaInv^2=2*y := by
  have hz := Field.mul_inv_cancel htwo
  grind

theorem shell_group_phase (omega d gammaInv eig : R)
    (hz : eig+d^2*gammaInv^2/2=0) (h : omega^2=d^2) :
    eig+omega^2*gammaInv^2/2=0 := by grind

/-- Both one-sided clock branches have the same flux weight, while
their equal positive endpoint contributions sum to a full weight. -/
theorem endpoint_half (normFactor : R) (htwo : (2:R)≠0) :
    normFactor/2+normFactor/2=normFactor := by
  have hz := Field.mul_inv_cancel htwo
  grind

theorem branch_zero_phase (e sign : R) (h:e=0) : sign*e=0 := by grind

end Field

section Ordered
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem positive_branch_sum (x y : R) (hx:0≤x) (hy:0≤y) :
    0≤x+y := by grind

theorem compression_norm_estimate (x bound prob : R)
    (_hp:0≤prob) (hprob:prob≤1) (hb:0≤bound) (hx:x≤bound*prob) :
    x≤bound := by
  have h := OrderedRing.mul_nonneg hb (show 0≤1-prob by grind)
  grind

end Ordered

#print axioms transverse_split
#print axioms flux_coarea
#print axioms endpoint_half
#print axioms compression_norm_estimate
end LQG.Phenomenology.SchemeAGowdyFluxThresholdRigging
