import LQG.Continuum.EPRLNativeCommonCoherentLift
import LQG.Continuum.EPRLNativeCommonCoherentOrientation

/-! Reference-phase coherence for the actual original spinor lift.
After the one common native tetra rotation, first-jet equality of
the physical rest normals implies first-jet equality of their
actual normalized coherent projections. -/
namespace LQG.Continuum.EPRLNativeCommonCoherentLift
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLNativeClosureTransport (bloch_pauli_expansion)
open LQG.Continuum.EPRLNativeMixedGroup (boundary_axis_smooth)
open LQG.Continuum.EPRLOriginalAlignmentTangent
open LQG.Continuum.EPRLNativeSmoothCriticalChart (constant_phase_aligned)
open LQG.Continuum.EPRLOriginalSpinAction (dualBack dualBack_physical)
open Complex Filter
open scoped Topology ComplexConjugate
set_option maxHeartbeats 350000

/-- The actual normalized common lift is differentiable even in the
ambient real normal chart about the original unit reference. -/
lemma common_lift_differentiable (u0:Spinor) (hu:sizeSq u0=1):
    DifferentiableAt ℝ (fun n:Fin 3→ℝ=>commonCoherentLift n u0)
      (fun k=>boundaryAxis k u0) := by
  let n0:Fin 3→ℝ:=fun k=>boundaryAxis k u0
  let p:(Fin 3→ℝ)→Spinor:=fun n=>act (normalProjector n) u0
  have hp0:p n0=u0:=by
    unfold p n0
    rw [normalProjector_reference u0 hu,ray_action,herm_self_size,hu,ofReal_one]
    simp [scale]
  have hp:ContDiffAt ℝ 2 p n0 := projected_normal_C2 (n:=id)
    (fun k=>(contDiff_apply ℝ _ k).contDiffAt) u0
  have hU:DifferentiableAt ℝ EPRLOriginalSpinAction.unitRay (p n0) := by
    rw [hp0]
    exact unitRay_differentiable u0 (unit_nonzero hu)
  exact hU.comp n0 (hp.differentiableAt (by norm_num))

/-- Actual original aligned coherent spinor has the SAME first jet
as the common chart's normalized coherent spinor, once the physical
three Pauli-normal first jets agree. The original reference phase is
fixed by projection onto the very same reference spinor, not fitted. -/
theorem actual_phase_matched_to_common_chart
    {a:ℝ→Spinor} {n:ℝ→Fin 3→ℝ}
    (u0:Spinor) (hu:sizeSq u0=1) (ha:ContDiffAt ℝ 2 a 0)
    (ha0:a 0=u0) (hau:∀ᶠ t in 𝓝 0,sizeSq (a t)=1)
    (hn:∀ k,ContDiffAt ℝ 2 (fun t=>n t k) 0)
    (hbase:∀ k,n 0 k=boundaryAxis k u0)
    (hjet:∀ k,deriv (fun t=>boundaryAxis k (a t)) 0=deriv (fun t=>n t k) 0):
    HasDerivAt (fun t=>alignedUnit (a t) u0)
      (deriv (fun t=>commonCoherentLift (n t) u0) 0) 0 := by
  let A:ℝ→Fin 3→ℝ:=fun t k=>boundaryAxis k (a t)
  let dN:Fin 3→ℝ:=fun k=>deriv (fun t=>n t k) 0
  let n0:Fin 3→ℝ:=fun k=>boundaryAxis k u0
  let L:(Fin 3→ℝ)→Spinor:=fun n=>commonCoherentLift n u0
  have hA0:A 0=n0:=by funext k;change boundaryAxis k (a 0)=boundaryAxis k u0;rw [ha0]
  have hn0:n 0=n0:=funext hbase
  have hDA:HasDerivAt A dN 0 := by
    apply hasDerivAt_pi.mpr
    intro k
    have hD:DifferentiableAt ℝ (fun t=>boundaryAxis k (a t)) 0 :=
      ((boundary_axis_smooth k).differentiable (by norm_num) (a 0)).comp 0
        (ha.differentiableAt (by norm_num))
    exact hD.hasDerivAt.congr_deriv (hjet k)
  have hDN:HasDerivAt n dN 0 := by
    apply hasDerivAt_pi.mpr
    intro k
    exact ((hn k).differentiableAt (by norm_num)).hasDerivAt
  have hL:DifferentiableAt ℝ L n0:=common_lift_differentiable u0 hu
  have hAL:=hL.hasFDerivAt.comp_hasDerivAt_of_eq 0 hDA hA0.symm
  have hNL:=hL.hasFDerivAt.comp_hasDerivAt_of_eq 0 hDN hn0.symm
  have he:(fun t=>alignedUnit (a t) u0)=ᶠ[𝓝 0](fun t=>L (A t)):=by
    filter_upwards [hau] with t ht
    exact alignedUnit_eq_common_lift (A t) (a t) u0 (bloch_pauli_expansion _ ht)
  have hAL' : HasDerivAt (fun t=>alignedUnit (a t) u0) (fderiv ℝ L n0 dN) 0 :=
    hAL.congr_of_eventuallyEq he
  exact hAL'.congr_deriv hNL.deriv.symm

/-- The phase correction is an actual smooth unit complex multiplier
of the original coherent spinor, on the same reference phase. Thus
using it in the original coherent action does not change any real
normal coordinate or the physical spinor ray. -/
def referencePhaseCurve (a:ℝ→Spinor) (u0:Spinor) (t:ℝ):ℂ:=
  herm (a t) (alignedUnit (a t) u0)

theorem actual_reference_phase_curve {a:ℝ→Spinor} (u0:Spinor) (hu:sizeSq u0=1)
    (ha:ContDiffAt ℝ 2 a 0) (ha0:a 0=u0)
    (hau:∀ᶠ t in 𝓝 0,sizeSq (a t)=1):
    referencePhaseCurve a u0 0=1 ∧ ContDiffAt ℝ 2 (referencePhaseCurve a u0) 0 ∧
      ∀ᶠ t in 𝓝 0,alignedUnit (a t) u0=scale (referencePhaseCurve a u0 t) (a t) ∧
        normSq (referencePhaseCurve a u0 t)=1 := by
  have haN:a 0≠(0,0):=by rw [ha0];exact unit_nonzero hu
  have hAlign:∃ c:ℂ,u0=scale c (a 0):=⟨1,by rw [ha0];simp [scale]⟩
  obtain ⟨h0,hS,hnear⟩:=constant_phase_aligned ha haN u0 hu hAlign
  refine ⟨?_,?_,?_⟩
  · unfold referencePhaseCurve
    rw [h0,ha0,herm_self_size,hu,ofReal_one]
  · unfold referencePhaseCurve herm
    exact ((Complex.conjCLE.contDiff.contDiffAt.comp 0 ha.fst).mul hS.fst).add
      ((Complex.conjCLE.contDiff.contDiffAt.comp 0 ha.snd).mul hS.snd)
  · filter_upwards [hau,hnear] with t ht hU
    obtain ⟨hunit,c,hc⟩:=hU
    have hc' : referencePhaseCurve a u0 t=c := by
      unfold referencePhaseCurve
      rw [hc,herm_scale_right,herm_self_size,ht,ofReal_one,mul_one]
    have hN : normSq c=1 := by
      rw [hc,sizeSq_scale,ht,mul_one] at hunit
      exact hunit
    rw [hc']
    exact ⟨hc,hN⟩

#print axioms common_lift_differentiable
#print axioms actual_phase_matched_to_common_chart
#print axioms actual_reference_phase_curve
end
end LQG.Continuum.EPRLNativeCommonCoherentLift
