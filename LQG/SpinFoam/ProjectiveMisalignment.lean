import LQG.SpinFoam.GeometricFace
import LQG.SpinFoam.RelativeEnvelope
import Mathlib.Topology.Order.Compact

/-! A frame-by-frame obstruction, computed directly from the boundary spinors.
If their pulled-back rays are distinct, the real action is separated from
zero *uniformly over the whole compact projective line*. No numerical
cutoff in the affine chart is needed. -/
namespace LQG.SpinFoam
open Complex Set Filter Metric
open scoped Topology
noncomputable section

def mismatch (X Y:Frame) (ξ η:Spinor):ℂ := areaDet (transport X⁻¹ ξ) (transport Y⁻¹ (antipode η))
private theorem pullback_inverse (X:Frame) (z:Spinor):transport X⁻¹ (transport X z)=z := by
  rw [←transport_mul_frame,mul_inv_cancel];apply Prod.ext <;> simp [transport]

theorem saturation_iff_zero_mismatch (X Y:Frame) {ξ η:Spinor} (hξ:sizeSq ξ=1) (hη:sizeSq η=1):
    (∃z:Spinor,z≠(0,0) ∧ lorentzRatio X Y z ξ η=1) ↔ mismatch X Y ξ η=0 := by
  have xnz:ξ≠(0,0):=by rintro rfl;simp [sizeSq] at hξ
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩:=(saturated_iff_aligned X Y hz hξ hη).mp h
    rw [mismatch,hc,hd,transport_scale,transport_scale,pullback_inverse,pullback_inverse];unfold areaDet scale;ring
  · intro h
    let z:=transport X⁻¹ ξ
    have hz:z≠(0,0):=transport_ne_zero _ xnz
    obtain ⟨d,hd⟩:=(det_zero_iff z _ hz).mp h
    have a:transport X z=ξ:=by simpa [z] using pullback_inverse X⁻¹ ξ
    have b:=congrArg (transport Y) hd
    have Yi:transport Y (transport Y⁻¹ (antipode η))=antipode η:=by simpa using pullback_inverse Y⁻¹ (antipode η)
    rw [Yi,transport_scale] at b
    exact ⟨z,hz,(saturated_iff_aligned X Y hz hξ hη).mpr ⟨⟨1,by simp [a,scale]⟩,⟨d,b⟩⟩⟩

private def unitRays : Set Spinor := {z | sizeSq z=1}
private theorem unitRays_compact : IsCompact unitRays := by
  have C:Continuous sizeSq:=by unfold sizeSq;fun_prop
  apply ((isCompact_closedBall (0:ℂ) 1).prod (isCompact_closedBall (0:ℂ) 1)).of_isClosed_subset
    (isClosed_eq C continuous_const)
  intro z hz
  change sizeSq z=1 at hz
  simp only [sizeSq,normSq_eq_norm_sq] at hz
  change z.1∈closedBall (0:ℂ) 1 ∧ z.2∈closedBall (0:ℂ) 1
  simp only [mem_closedBall,dist_zero_right]
  constructor <;> nlinarith [sq_nonneg ‖z.1‖,sq_nonneg ‖z.2‖,norm_nonneg z.1,norm_nonneg z.2]

private theorem projection_cont_at (X:Frame) (ξ:Spinor) {z:Spinor} (hz:z≠(0,0)):
    ContinuousAt (fun w=>projection (transport X w) ξ) z := by
  have h1:Continuous (fun w=>normSq (herm (transport X w) ξ)):=by
    simp only [herm,transport,normSq_eq_norm_sq];fun_prop
  have h2:Continuous (fun w=>sizeSq (transport X w)):=by
    simp only [sizeSq,transport,normSq_eq_norm_sq];fun_prop
  exact h1.continuousAt.div h2.continuousAt (sizeSq_pos (transport_ne_zero _ hz)).ne'

theorem projective_gap (X Y:Frame) {ξ η:Spinor} (hξ:sizeSq ξ=1) (hη:sizeSq η=1) (hm:mismatch X Y ξ η≠0):
    ∃ q:ℝ,0≤q ∧ q<1 ∧ ∀z:Spinor,z≠(0,0)→lorentzRatio X Y z ξ η≤q := by
  let F:=fun z=>lorentzRatio X Y z ξ η
  have nz{z:Spinor}(h:z∈unitRays):z≠(0,0):=by rintro rfl;change sizeSq (0,0)=1 at h;simp [sizeSq] at h
  have cont:ContinuousOn F unitRays:=fun z hz=> ((projection_cont_at X ξ (nz hz)).mul (projection_cont_at Y (antipode η) (nz hz))).continuousWithinAt
  have ne:Set.Nonempty unitRays:=⟨(1,0),by change sizeSq (1,0)=1;simp [sizeSq]⟩
  obtain ⟨w,hw,hmax⟩:=unitRays_compact.exists_isMaxOn ne cont
  have hle:F w≤1:=wedgeRatio_le_one (transport_ne_zero X (nz hw)) (transport_ne_zero Y (nz hw)) hξ hη
  have hne:F w≠1:=fun H=>hm ((saturation_iff_zero_mismatch X Y hξ hη).mp ⟨w,nz hw,H⟩)
  refine ⟨F w,mul_nonneg (projection_nonneg ..) (projection_nonneg ..),lt_of_le_of_ne hle hne,?_⟩
  intro z hz
  have hscale:(↑(Real.sqrt (sizeSq z))⁻¹:ℂ)≠0:=ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (sizeSq_pos hz)).ne')
  have H:=hmax (show unitRay z∈unitRays from unitRay_norm hz)
  change lorentzRatio X Y (unitRay z) ξ η≤F w at H
  rwa [unitRay,lorentzRatio_projective X Y hscale] at H

#print axioms saturation_iff_zero_mismatch
#print axioms projective_gap
end
end LQG.SpinFoam
