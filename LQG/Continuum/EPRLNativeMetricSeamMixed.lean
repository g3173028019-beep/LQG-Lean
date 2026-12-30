import LQG.Continuum.EPRLNativeSmoothCriticalChart
import LQG.Continuum.EPRLNativeFixedReferenceSeam

/-! The actual original shared-normal stationary row along a matched
smooth metric critical chart. The interface is a physically identified
common coherent seam, not independent endpoint normal variations.
The fixed reference is evaluated only at the original basepoint. -/
namespace LQG.Continuum.EPRLNativeMetricSeamMixed
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLOriginalSpinAction (dualBack dualBack_physical normalLine)
open LQG.Continuum.EPRLOriginalMixedProbe
open LQG.Continuum.EPRLOriginalFixedReferenceLog
open LQG.Continuum.EPRLOriginalRealLoss
open LQG.Continuum.EPRLNativeSmoothCriticalChart
open LQG.Continuum.EPRLNativeFixedReferenceSeam
open Complex Filter
open scoped Topology
set_option maxHeartbeats 400000

variable {X₁ Y₁ X₂ Y₂ : ℝ→Frame} {r₁ r₂ : ℝ→ℝ}
variable {z₁ xi₁ eta₁ z₂ xi₂ eta₂ : Spinor}

/-- Read the four actual original endpoint spinors of the checked
smooth critical-face chart. -/
def chartOriginalData {X Y:ℝ→Frame} {r:ℝ→ℝ} {z0 xi0 eta0:Spinor}
    (C:SmoothFaceChart X Y r z0 xi0 eta0) (t:ℝ):EndData :=
  ((transport (X t) (C.z t),transport (Y t) (C.z t)),(C.xi t,C.eta t))

lemma saturated_chart_angular_nonzero {X Y:Frame} {z xi eta:Spinor}
    (h:lorentzRatio X Y z xi eta=1) :
    angular (transport X z) (transport Y z) xi eta≠0 := by
  intro hb
  have he := angular_normSq (transport X z) (transport Y z) xi eta
  change normSq (angular (transport X z) (transport Y z) xi eta)=lorentzRatio X Y z xi eta at he
  rw [hb,h,normSq_zero] at he
  norm_num at he

lemma chart_reference_nearby {X Y:ℝ→Frame} {r:ℝ→ℝ} {z0 xi0 eta0:Spinor}
    (C:SmoothFaceChart X Y r z0 xi0 eta0) (gamma:ℝ)
    (hX:∀ a b,ContDiffAt ℝ 2 (fun t=>(X t).val a b) 0)
    (hY:∀ a b,ContDiffAt ℝ 2 (fun t=>(Y t).val a b) 0) :
    ∀ᶠ t in 𝓝 0,actualKernel gamma (chartOriginalData C t) /
      actualKernel gamma (chartOriginalData C 0)∈slitPlane := by
  let D:ℝ→EndData:=chartOriginalData C
  have h0:=C.critical.self_of_nhds
  have ha : (D 0).1.1 ≠ (0,0) := transport_ne_zero _ h0.1
  have hb : (D 0).1.2 ≠ (0,0) := transport_ne_zero _ h0.1
  have hAng:=saturated_chart_angular_nonzero h0.2.2.2.1
  have hK0 : actualKernel gamma (D 0)≠0 := by
    change coherentKernel 1 (gamma/2) (transport (X 0) (C.z 0))
      (transport (Y 0) (C.z 0)) (C.xi 0) (C.eta 0)≠0
    simp [coherentKernel,hAng,Complex.exp_ne_zero]
  have hD : ContDiffAt ℝ 2 D 0 := by
    unfold D chartOriginalData
    exact ((transported_smooth hX C.z_smooth).prodMk (transported_smooth hY C.z_smooth)).prodMk
      (C.xi_smooth.prodMk C.eta_smooth)
  have hK : ContinuousAt (fun t=>actualKernel gamma (D t)) 0 :=
    ((actualKernel_smooth gamma (D 0) ha hb).comp 0 hD).continuousAt
  have hQ : ContinuousAt (fun t=>actualKernel gamma (D t)/actualKernel gamma (D 0)) 0:=hK.div_const _
  have hs0 : actualKernel gamma (D 0)/actualKernel gamma (D 0)∈slitPlane := by
    rw [div_self hK0];exact one_mem_slitPlane
  exact hQ.eventually_mem (isOpen_slitPlane.mem_nhds hs0)

/-- Inverting the actual nonzero coherent alignment obtains the
transported-end scalar multiplying the common unit normal. -/
lemma aligned_end_scale {a u:Spinor} (hu:sizeSq u=1) (h:∃ c:ℂ,u=scale c a) :
    ∃ c:ℂ,a=scale c u := by
  obtain ⟨c,hc⟩:=h
  have hcn:c≠0:=by
    intro h0
    apply unit_nonzero hu
    rw [hc,h0]
    apply Prod.ext <;> simp [scale]
  refine ⟨c⁻¹,?_⟩
  rw [hc]
  apply Prod.ext <;> simp [scale,←mul_assoc,hcn]

/-- Literal two-wedge original shared-normal probe on the actual
metric critical data with the original base references. The normal
varies in one common normalized unit line, with the dual orientation
on the adjacent face. -/
def chartSeamAction
    (F:SmoothFaceChart X₁ Y₁ r₁ z₁ xi₁ eta₁)
    (B:SmoothFaceChart X₂ Y₂ r₂ z₂ xi₂ eta₂)
    (gamma:ℝ) (j:ℝ→ℝ) (w:Spinor) (t s:ℝ):ℂ :=
  fixedReferenceLog gamma (j t) (actualKernel gamma (chartOriginalData F 0))
    ((chartOriginalData F t).1,(normalLine (F.xi t) w s,F.eta t))+
  fixedReferenceLog gamma (j t) (actualKernel gamma (chartOriginalData B 0))
    ((chartOriginalData B t).1,(B.xi t,dualBack (normalLine (F.xi t) w s)))

/-- Along the genuine critical metric chart every physical shared
normal direction has zero complex partial derivative. The only
gluing hypothesis is the actual shared coherent normal and its
opposite orientation; local alignment is recovered from the original
saturation equations, and fixed-reference regularity from smoothness. -/
theorem actual_metric_chart_seam_gradient
    (F:SmoothFaceChart X₁ Y₁ r₁ z₁ xi₁ eta₁)
    (B:SmoothFaceChart X₂ Y₂ r₂ z₂ xi₂ eta₂)
    (gamma:ℝ) (j:ℝ→ℝ)
    (hX₁:∀ a b,ContDiffAt ℝ 2 (fun t=>(X₁ t).val a b) 0)
    (hY₁:∀ a b,ContDiffAt ℝ 2 (fun t=>(Y₁ t).val a b) 0)
    (hX₂:∀ a b,ContDiffAt ℝ 2 (fun t=>(X₂ t).val a b) 0)
    (hY₂:∀ a b,ContDiffAt ℝ 2 (fun t=>(Y₂ t).val a b) 0)
    (hseam:∀ᶠ t in 𝓝 0,B.eta t=dualBack (F.xi t)) :
    ∀ᶠ t in 𝓝 0,∀ w:Spinor,HasDerivAt (chartSeamAction F B gamma j w t) 0 0 := by
  filter_upwards [F.critical,B.critical,hseam,
    chart_reference_nearby F gamma hX₁ hY₁,chart_reference_nearby B gamma hX₂ hY₂] with t hF hB hS hRF hRB
  intro w
  have hUF := hF.2.1
  have hSF := hF.2.2.2.1
  have hSB := hB.2.2.2.1
  have hFF:∃ c:ℂ,F.xi t=scale c (transport (X₁ t) (F.z t)) :=
    ((saturated_iff_aligned (X₁ t) (Y₁ t) hF.1 hUF hF.2.2.1).mp hSF).1
  have hBB:∃ c:ℂ,F.xi t=scale c (transport (Y₂ t) (B.z t)) := by
    obtain ⟨c,hc⟩:=((saturated_iff_aligned (X₂ t) (Y₂ t) hB.1 hB.2.1 hB.2.2.1).mp hSB).2
    rw [hS,dualBack_physical] at hc
    exact ⟨c,hc⟩
  obtain ⟨alpha,hA⟩:=aligned_end_scale hUF hFF
  obtain ⟨beta,hB'⟩:=aligned_end_scale hUF hBB
  have ha:=saturated_chart_angular_nonzero hSF
  have hb:=saturated_chart_angular_nonzero hSB
  rw [hA] at ha
  rw [hB',hS] at hb
  unfold chartOriginalData at hRF hRB
  rw [hA] at hRF
  rw [hB',hS] at hRB
  unfold chartSeamAction chartOriginalData
  rw [hA,hB']
  exact actual_fixed_reference_seam_derivative gamma (j t) _ _ alpha beta
    (F.xi t) w (transport (Y₁ t) (F.z t)) (F.eta t)
    (transport (X₂ t) (B.z t)) (B.xi t) hUF ha hb hRF hRB

/-- The actual metric mixed derivative of the shared normal row is
zero, even for a varying physical tangent direction. This is the
normal-coordinate component of the original reduced metric gradient,
prior to any Schur or Fourier step. -/
theorem actual_metric_chart_seam_mixed
    (F:SmoothFaceChart X₁ Y₁ r₁ z₁ xi₁ eta₁)
    (B:SmoothFaceChart X₂ Y₂ r₂ z₂ xi₂ eta₂)
    (gamma:ℝ) (j:ℝ→ℝ) (w:ℝ→Spinor)
    (hX₁:∀ a b,ContDiffAt ℝ 2 (fun t=>(X₁ t).val a b) 0)
    (hY₁:∀ a b,ContDiffAt ℝ 2 (fun t=>(Y₁ t).val a b) 0)
    (hX₂:∀ a b,ContDiffAt ℝ 2 (fun t=>(X₂ t).val a b) 0)
    (hY₂:∀ a b,ContDiffAt ℝ 2 (fun t=>(Y₂ t).val a b) 0)
    (hseam:∀ᶠ t in 𝓝 0,B.eta t=dualBack (F.xi t)) :
    HasDerivAt (fun t=>deriv (chartSeamAction F B gamma j (w t) t) 0) 0 0 := by
  have he : (fun t=>deriv (chartSeamAction F B gamma j (w t) t) 0)=ᶠ[𝓝 0](fun _ : ℝ => (0:ℂ)) :=
    (actual_metric_chart_seam_gradient F B gamma j hX₁ hY₁ hX₂ hY₂ hseam).mono
      (fun t ht=>(ht (w t)).deriv)
  exact (hasDerivAt_const (0:ℝ) (0:ℂ)).congr_of_eventuallyEq he

#print axioms chart_reference_nearby
#print axioms actual_metric_chart_seam_gradient
#print axioms actual_metric_chart_seam_mixed
end
end LQG.Continuum.EPRLNativeMetricSeamMixed
