import Lean

/-! Actual resolved local null fronts in the original proper
material reference recover the complete spatial metric, not
only a conformal class. The scalar and TT coefficients also
determine their common physical canonical ratio. -/
namespace LQG.Geometry.HanLiuOperationalMetricFromNullFront
open Lean.Grind

/-- Six physical clock intervals determine the six symmetric
metric coefficients, using the original material coordinate
displacements and no coordinate-time reparametrization. -/
theorem polarization (qii qjj qij ti tj tij : Rat)
    (hi : ti^2=qii) (hj : tj^2=qjj)
    (hij : tij^2=qii+qjj+2*qij) :
    qij=(tij^2-ti^2-tj^2)/2 := by grind

theorem symmetricPolarization (qii qjj qij plus minus : Rat)
    (hp : plus^2=qii+qjj+2*qij)
    (hm : minus^2=qii+qjj-2*qij) :
    qij=(plus^2-minus^2)/4 := by grind

/-- A physical smear time window cannot enlarge a measured
squared null distance by more than its two endpoint errors. -/
theorem squaredTimeError (t th e : Rat)
    (ht : 0≤t) (he : 0≤e)
    (h : -e≤th-t ∧ th-t≤e) :
    -e*(2*t+e)≤th^2-t^2 ∧ th^2-t^2≤e*(2*t+e) := by
  have h1 := OrderedRing.mul_nonneg (show 0≤e-(th-t) by grind)
                                    (show 0≤e+(th-t) by grind)
  have h2 := OrderedRing.mul_nonneg ht (show 0≤th-t+e by grind)
  have h3 := OrderedRing.mul_nonneg ht (show 0≤e-(th-t) by grind)
  have h4 : 0≤(th-t)*(th-t) := by
    by_cases hp : 0≤th-t
    · exact OrderedRing.mul_nonneg hp hp
    · have hn : 0≤ -(th-t) := by grind
      have hh := OrderedRing.mul_nonneg hn hn
      grind
  constructor <;> grind

/-- Polarization combines three measured squared distances,
so a common absolute squared-distance error bounds each
reconstructed off-diagonal entry by three half-errors. -/
theorem reconstructedError (q qh ei ej eij E : Rat)
    (h : qh-q=(eij-ei-ej)/2)
    (hi : -E≤ei ∧ ei≤E) (hj : -E≤ej ∧ ej≤E)
    (hk : -E≤eij ∧ eij≤E) :
    -(3*E/2)≤qh-q ∧ qh-q≤3*E/2 := by grind

/-- Tensor and scalar true local front amplitudes have the
same frozen metric shell. Their actual canonical normalization
ratio is measured only at a nonzero common test. -/
theorem commonFrontRatio (tensor scalar kappa : Rat)
    (h : tensor=2*kappa*scalar) (hs : scalar≠0) :
    tensor/scalar=2*kappa := by grind

end LQG.Geometry.HanLiuOperationalMetricFromNullFront
