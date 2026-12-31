import LQG.Continuum.EPRLNativeGeometricRowEndpoint
import LQG.Continuum.EPRLNativeActualSchurMetricLift
import Mathlib.Tactic
import LQG.Continuum.EPRLNativeCoherentSpinPhaseCancellation
import LQG.Continuum.EPRLNativeIntrinsicSpinPhaseRegister
import LQG.Continuum.EPRLNativeGeometricSewnRows
import LQG.Continuum.EPRLNativeStarParity
import LQG.Continuum.EPRLNativeOriginalHingeSource
import LQG.Continuum.EPRLNativeActualFullMetric
import LQG.Continuum.EPRLNativeActualGlobalInverse
import LQG.Continuum.EPRLNativeConcreteFixedArea

namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLOriginalMixedProbe
open LQG.Continuum.EPRLOriginalFixedReferenceLog
open LQG.Continuum.EPRLNativeCommonCoherentLift
open Complex Filter
open scoped Topology ComplexConjugate

def twistLog (B c d : ℝ → ℂ) (t : ℝ) : ℂ :=
  2 * Complex.log (c t / d t * Complex.exp ((B t - B 0)/2))

theorem twistLog_jet {B c d : ℝ → ℂ} {b u v : ℂ}
    (hb : HasDerivAt B b 0) (hc : HasDerivAt c u 0)
    (hd : HasDerivAt d v 0) (hc0 : c 0 = 1) (hd0 : d 0 = 1) :
    HasDerivAt (twistLog B c d) (b + (2*u - 2*v)) 0 := by
  have hquot : HasDerivAt (fun t => c t / d t) (u - v) 0 := by
    simpa [hc0,hd0] using! hc.div hd (by simp [hd0])
  have hexp : HasDerivAt (fun t => Complex.exp ((B t - B 0)/2)) (b/2) 0 := by
    simpa using ((hb.sub_const (B 0)).div_const (2:ℂ)).cexp
  have hmul : HasDerivAt
      (fun t => c t / d t * Complex.exp ((B t - B 0)/2)) (u-v+b/2) 0 := by
    simpa [hc0,hd0] using hquot.fun_mul hexp
  have hlog := hmul.clog_real (by
    simp only [hc0,hd0,div_one,sub_self,zero_div,Complex.exp_zero,one_mul]
    exact one_mem_slitPlane)
  unfold twistLog
  apply (hlog.const_mul (2:ℂ)).congr_deriv
  simp only [hc0,hd0,div_one,sub_self,zero_div,Complex.exp_zero,one_mul]
  ring

/-- With the opposite endpoint rephased inversely, the actual kernel
acquires precisely the phase quotient before taking a logarithm. -/
theorem twist_kernel_pair (gamma : ℝ) (D : EndData) (c d : ℂ) :
    actualKernel gamma (D.1,(scale c D.2.1,scale d⁻¹ D.2.2)) =
        (c / d) * actualKernel gamma D := by
  rw [actualKernel_phase_pair,div_eq_mul_inv]

/-- One shared (not separately counted) geometric phase on a moving
kernel, measured relative to its original reference value. -/
theorem twist_kernel_log_jet (gamma : ℝ) (D : ℝ → EndData) {B c d : ℝ → ℂ}
    {b u v : ℂ} (hb : HasDerivAt B b 0) (hc : HasDerivAt c u 0)
    (hd : HasDerivAt d v 0) (hc0 : c 0 = 1) (hd0 : d 0 = 1)
    (hB : ∀ᶠ t in 𝓝 (0:ℝ), actualKernel gamma (D t) / actualKernel gamma (D 0) =
      Complex.exp ((B t - B 0)/2)) :
    HasDerivAt (fun t => 2 * Complex.log
      (actualKernel gamma ((D t).1,(scale (c t) (D t).2.1,scale ((d t)⁻¹) (D t).2.2)) /
        actualKernel gamma (D 0))) (b + (2*u - 2*v)) 0 := by
  apply (twistLog_jet hb hc hd hc0 hd0).congr_of_eventuallyEq
  filter_upwards [hB] with t ht
  unfold twistLog
  rw [twist_kernel_pair, mul_div_assoc (c t / d t) (actualKernel gamma (D t)), ht]

/-- The same jet obtained directly from the raw moving kernel. The
only reference denominator is the old physical kernel. -/
theorem twist_kernel_direct_jet (gamma : ℝ) (D : ℝ → EndData)
    {c d : ℝ → ℂ} {k u v : ℂ}
    (hk : HasDerivAt (fun t => actualKernel gamma (D t)) k 0)
    (h0 : actualKernel gamma (D 0) ≠ 0)
    (hc : HasDerivAt c u 0) (hd : HasDerivAt d v 0)
    (hc0 : c 0 = 1) (hd0 : d 0 = 1) :
    HasDerivAt (fun t => 2 * Complex.log
      (actualKernel gamma ((D t).1,(scale (c t) (D t).2.1,scale ((d t)⁻¹) (D t).2.2)) /
        actualKernel gamma (D 0)))
      (2*(k / actualKernel gamma (D 0)) + (2*u - 2*v)) 0 := by
  let K := actualKernel gamma (D 0)
  have he : actualKernel gamma (D 0) / K = 1 := div_self h0
  have hquot : HasDerivAt (fun t => c t / d t) (u - v) 0 := by
    simpa [hc0,hd0] using! hc.div hd (by simp [hd0])
  have hr : HasDerivAt (fun t => actualKernel gamma (D t) / K) (k / K) 0 :=
    hk.div_const K
  have hprod : HasDerivAt
      (fun t => c t / d t * (actualKernel gamma (D t) / K)) (u-v+k/K) 0 := by
    simpa only [hc0,hd0,div_one,he,mul_one,one_mul] using hquot.fun_mul hr
  have hlog := hprod.clog_real (by
    simp only [hc0,hd0,div_one,he,one_mul]
    exact one_mem_slitPlane)
  have hjet : HasDerivAt
      (fun t => 2 * Complex.log (c t / d t * (actualKernel gamma (D t) / K)))
      (2*(k/K)+(2*u-2*v)) 0 := by
    apply (hlog.const_mul (2:ℂ)).congr_deriv
    simp only [hc0,hd0,div_one,he,one_mul]
    ring
  apply hjet.congr_of_eventuallyEq
  filter_upwards with t
  rw [twist_kernel_pair, mul_div_assoc (c t / d t) (actualKernel gamma (D t))]

end
end LQG.Continuum.EPRLNativeSewnIncidence

namespace LQG.Continuum.EPRLNativeCommonCoherentLift
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLOriginalMixedProbe
open LQG.Continuum.EPRLOriginalFixedReferenceLog
open LQG.Continuum.EPRLOriginalSpinAction (dualBack)
open LQG.Continuum.EPRLNativeSewnIncidence (PhaseKey phaseKey)
open Complex Filter
open scoped Topology ComplexConjugate
set_option maxHeartbeats 420000

variable (A : PhaseKey → ℝ → Spinor) (u0 : PhaseKey → Spinor)
  (hU : ∀ k, sizeSq (u0 k) = 1)
  (hA : ∀ k, ContDiffAt ℝ 2 (A k) 0)
  (hA0 : ∀ k, A k 0 = u0 k)
  (hAU : ∀ k, ∀ᶠ t in 𝓝 0, sizeSq (A k t) = 1)

include hU hA hA0 hAU in
theorem actual_physical_key_dual_jet (k : PhaseKey) :
    let c := referencePhaseCurve (A k) (u0 k)
    let d := referencePhaseCurve (fun t => dualBack (A k t)) (dualBack (u0 k))
    c 0 = 1 ∧ d 0 = 1 ∧ HasDerivAt c (deriv c 0) 0 ∧
    HasDerivAt d (-(deriv c 0)) 0 ∧
    (∀ᶠ t in 𝓝 0, normSq (c t) = 1 ∧ c t * d t = 1) := by
  let c := referencePhaseCurve (A k) (u0 k)
  let d := referencePhaseCurve (fun t => dualBack (A k t)) (dualBack (u0 k))
  have ed : d = fun t => conj (c t) :=
    funext (actual_reference_phase_dual (A k) (u0 k))
  obtain ⟨h0,hs,he⟩ := actual_reference_phase_curve (u0 k) (hU k) (hA k) (hA0 k) (hAU k)
  have hc : HasDerivAt c (deriv c 0) 0 := (hs.differentiableAt (by norm_num)).hasDerivAt
  have hu : ∀ᶠ t in 𝓝 0, normSq (c t) = 1 := he.mono fun _ h => h.2
  have hd : HasDerivAt (fun t => conj (c t)) (conj (deriv c 0)) 0 :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hc
  have h0c : c 0 = 1 := h0
  rw [unit_phase_tangent_reverse hc h0c hu] at hd
  change c 0 = 1 ∧ d 0 = 1 ∧ HasDerivAt c (deriv c 0) 0 ∧
    HasDerivAt d (-(deriv c 0)) 0 ∧
    (∀ᶠ t in 𝓝 0, normSq (c t) = 1 ∧ c t * d t = 1)
  rw [ed]
  refine ⟨h0c,by simp [h0c],hc,hd,?_⟩
  filter_upwards [hu] with t ht
  refine ⟨ht,?_⟩
  rw [mul_comm, ← Complex.normSq_eq_conj_mul_self,ht,ofReal_one]

include hU hA hA0 hAU in
theorem actual_key_kernel_ratio (f : Fin 24) (i : Fin 10) (gamma : ℝ)
    (F : ℝ → EndData) (hF : DifferentiableAt ℝ F 0)
    (ha : (F 0).1.1 ≠ (0,0)) (hb : (F 0).1.2 ≠ (0,0))
    (hk : actualKernel gamma (F 0) ≠ 0) :
    let k := phaseKey f i true
    let l := phaseKey f i false
    let c := referencePhaseCurve (A k) (u0 k)
    let d := referencePhaseCurve (fun t => dualBack (A l t)) (dualBack (u0 l))
    let G := fun t => ((F t).1,(scale (c t) (F t).2.1,scale (d t) (F t).2.2))
    (∀ᶠ t in 𝓝 0, actualKernel gamma (G t) / actualKernel gamma (F t) = c t * d t) ∧
    HasDerivAt (fun t => actualKernel gamma (G t) / actualKernel gamma (F t))
      ((actualIntrinsicPhaseRegister A u0 k - actualIntrinsicPhaseRegister A u0 l)/2) 0 := by
  let k := phaseKey f i true
  let l := phaseKey f i false
  let c := referencePhaseCurve (A k) (u0 k)
  let d := referencePhaseCurve (fun t => dualBack (A l t)) (dualBack (u0 l))
  let G : ℝ → EndData := fun t => ((F t).1,(scale (c t) (F t).2.1,scale (d t) (F t).2.2))
  have hk' := actual_physical_key_dual_jet A u0 hU hA hA0 hAU k
  have hl' := actual_physical_key_dual_jet A u0 hU hA hA0 hAU l
  have hc0 : c 0 = 1 := hk'.1
  have hd0 : d 0 = 1 := hl'.2.1
  have hc : HasDerivAt c (deriv c 0) 0 := hk'.2.2.1
  have hd : HasDerivAt d (-(deriv (referencePhaseCurve (A l) (u0 l)) 0)) 0 := hl'.2.2.2.1
  have hcK : ContinuousAt (fun t => actualKernel gamma (F t)) 0 :=
    ((actualKernel_smooth gamma (F 0) ha hb).continuousAt).comp hF.continuousAt
  have he : (fun t => actualKernel gamma (G t) / actualKernel gamma (F t)) =ᶠ[𝓝 0]
      (fun t => c t * d t) := by
    filter_upwards [hcK.eventually_ne hk] with t ht
    change actualKernel gamma (G t) / actualKernel gamma (F t) = c t * d t
    exact (div_eq_iff ht).mpr (actualKernel_phase_pair gamma (F t) (c t) (d t))
  refine ⟨he,?_⟩
  apply ((hc.fun_mul hd).congr_of_eventuallyEq he).congr_deriv
  rw [hc0,hd0]
  unfold actualIntrinsicPhaseRegister c
  ring

/- Exact two-sided cancellation, even where one physical kernel vanishes. -/
include hU hA hA0 hAU in
theorem actual_shared_key_product (k : PhaseKey) (gamma : ℝ) (F B : ℝ → EndData) :
    let c := referencePhaseCurve (A k) (u0 k)
    let d := referencePhaseCurve (fun t => dualBack (A k t)) (dualBack (u0 k))
    ∀ᶠ t in 𝓝 0,
      actualKernel gamma ((F t).1,(scale (c t) (F t).2.1,(F t).2.2)) *
      actualKernel gamma ((B t).1,((B t).2.1,scale (d t) (B t).2.2)) =
      actualKernel gamma (F t) * actualKernel gamma (B t) := by
  let c := referencePhaseCurve (A k) (u0 k)
  let d := referencePhaseCurve (fun t => dualBack (A k t)) (dualBack (u0 k))
  have hu : ∀ᶠ t in 𝓝 0, c t * d t = 1 :=
    (actual_physical_key_dual_jet A u0 hU hA hA0 hAU k).2.2.2.2.mono (fun _ h => h.2)
  filter_upwards [hu] with t ht
  have hF : actualKernel gamma ((F t).1,(scale (c t) (F t).2.1,(F t).2.2)) =
      c t * actualKernel gamma (F t) := by
    simpa [scale] using actualKernel_phase_pair gamma (F t) (c t) 1
  have hB : actualKernel gamma ((B t).1,((B t).2.1,scale (d t) (B t).2.2)) =
      d t * actualKernel gamma (B t) := by
    simpa [scale] using actualKernel_phase_pair gamma (B t) 1 (d t)
  exact (congrArg₂ (· * ·) hF hB).trans (by rw [mul_mul_mul_comm,ht,one_mul])

end
end LQG.Continuum.EPRLNativeCommonCoherentLift

namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse EPRLNativeWedgeDerivative EPRLBulkGeometricPencil
open EPRLNativeOriginalHingeSource EPRLNativeSignedAngleChart
open EPRLNativeCriticalFrames EPRLNativeSmoothCriticalChart
open LQG.SpinFoam
open scoped Matrix BigOperators
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

private theorem liveTranslatedTable :
    ∀ f : Fin 24, ∀ i : Fin 10,
      translatedFlag f i ∈ faceFlags (triType (triInc f i)).1 (triType (triInc f i)).2 := by
  decide +kernel

theorem liveTranslatedMem (r : Fin 40) (f : Fin 24) (i : Fin 10)
    (h : globalSlot f (.inl i) = .inr (.inl r)) :
    translatedFlag f i ∈ faceFlags (realRow r).1 (realRow r).2 := by
  rw [← (actual_row_slot r f i).mp h]
  exact liveTranslatedTable f i

/-- Select the CP1 ray from the original critical-face existence theorem.
Only the sign-fixed aligned local gradient is taken here. -/
def liveWedge (g:ℝ) (r:Fin 40) (f:Fin 24) (i j:Fin 10) (t:ℝ) : ℂ :=
  if h : globalSlot f (.inl i) = .inr (.inl r) then
    let F := translatedFlag f i
    let a := (ed[j.val]!).1
    let b := (ed[j.val]!).2
    let hf := liveTranslatedMem r f i h
    let X := frameA (realRow r) (actual_row_mem r) F hf a b
    let Y := frameB (realRow r) (actual_row_mem r) F hf a b
    let S := actual_original_wedge_source g (realRow r) (actual_row_mem r) F hf a b
    let C := S.choose_spec.choose_spec.choose_spec.choose
    actualWedgeSpinRow g X Y C.z (fun _ => hingeArea r) t
  else 0

theorem liveWedge_jet (g:ℝ) (r:Fin 40) (f:Fin 24) (i j:Fin 10)
    (h:globalSlot f (.inl i)=.inr (.inl r)) :
    HasDerivAt (liveWedge g r f i j)
      ((Complex.I*(g:ℂ))*(2*(hingeArea r:ℂ)*(729/4096))*(localWedgeCoeff f i j:ℂ)) 0 := by
  let F := translatedFlag f i
  let a := (ed[j.val]!).1
  let b := (ed[j.val]!).2
  let hf := liveTranslatedMem r f i h
  let S := actual_original_wedge_source g (realRow r) (actual_row_mem r) F hf a b
  have hd := S.choose_spec.choose_spec.choose_spec.choose_spec (fun _ => hingeArea r)
  unfold liveWedge
  simp only [dite_eq_left h]
  apply hd.congr_deriv
  rw [hingeGram_area_join]
  unfold localWedgeCoeff
  rw [(actual_row_slot r f i).mp h]
  dsimp only [F,a,b]
  cases ep : ed[j.val]! with
  | mk u v =>
    dsimp only
    push_cast
    ring

end
end LQG.Continuum.EPRLNativeSewnIncidence

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeConcreteBoundaryChart
open LQG.Continuum.EPRLNativeFiveGramChart
open LQG.Continuum.EPRLNativeSewnIncidence
open LQG.Continuum.EPRLNativeSchurLossAlgebra
open LQG.Continuum.EPRLNativeFullLocalAction
open LQG.Continuum.EPRLNativeMixedGroup
open LQG.Continuum.EPRLOriginalGroupLinearization
open LQG.Continuum.EPRLOriginalAngularLinearization
open LQG.Continuum.EPRLNativeVertexHessian
open Filter Complex Finset Matrix
open scoped Topology BigOperators Matrix
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

theorem physical_local_loss_kernel (f:Fin 24) (S:CriticalConfiguration)
    (hframe:S.D.frame=nativeFrame (nativeFlagOf f) (native_flagOf_mem f))
    (hclose:∀ a k,(∑ e:Face,if e.val.1=a then physicalArea (nativeFlagOf f) e.val.1 e.val.2*boundaryAxis k (S.D.front e)
      else if e.val.2=a then physicalArea (nativeFlagOf f) e.val.1 e.val.2*boundaryAxis k (S.D.back e) else 0)=0)
    (B:NativeBoundaryChart S) (gamma:ℝ) (one:∀ e,S.D.twoSpin e=1)
    (hB:∀ a,∀ᶠ x in 𝓝 (0:TetraDomain),(∀ i,sizeSq (chartTetraSpin B a i x)=1) ∧
      fiveGram (chartTetraNormal B a x)=fiveGram (nativeTetraNormal S a)+x) :
    (∀ u,0≤localLoss (physicalLocalSchur S B (nativeFlagOf f) gamma) u) ∧
    (∀ u,localLoss (physicalLocalSchur S B (nativeFlagOf f) gamma) u=0 →
      ∃ p,u=nativeLocalMetric concreteNativeShape f p) := by
  apply concrete_local_Schur_kernel f
    (fullHuu S B (nativeFlagOf f) gamma) (fullHub S B (nativeFlagOf f) gamma)
    (fullHbu S B (nativeFlagOf f) gamma) (fullHbb S B (nativeFlagOf f) gamma)
  · exact physical_internal_block_unit _ _ _ (native_flagOf_mem f) _ one hframe
  · exact actual_fullBlock_symm S B (nativeFlagOf f) gamma one
  · intro z
    change 0 ≤ realLoss (fullBlock S B (nativeFlagOf f) gamma) z
    rw [fullBlock_realLoss]
    exact neg_nonneg.mpr (actual_full_loss_nonpositive (f:=nativeFlagOf f)
      (hf:=native_flagOf_mem f) S hframe hclose B gamma one (coordinateDirection z))
  · intro z hL hU
    change realLoss (fullBlock S B (nativeFlagOf f) gamma) z=0 at hL
    rw [fullBlock_realLoss,neg_eq_zero] at hL
    exact actual_full_real_metric f S hframe hclose B gamma one hB (coordinateDirection z)
      hL (fullBlock_internal_mixed S B (nativeFlagOf f) gamma z hU)

theorem physical_all_loss_kernel (gamma:ℝ) (S:Fin 24→CriticalConfiguration)
    (B:∀ f,NativeBoundaryChart (S f))
    (one:∀ f e,(S f).D.twoSpin e=1)
    (hframe:∀ f,(S f).D.frame=nativeFrame (nativeFlagOf f) (native_flagOf_mem f))
    (hclose:∀ f a k,(∑ e:Face,if e.val.1=a then physicalArea (nativeFlagOf f) e.val.1 e.val.2*boundaryAxis k ((S f).D.front e)
      else if e.val.2=a then physicalArea (nativeFlagOf f) e.val.1 e.val.2*boundaryAxis k ((S f).D.back e) else 0)=0)
    (hB:∀ f a,∀ᶠ x in 𝓝 (0:TetraDomain),(∀ i,sizeSq (chartTetraSpin (B f) a i x)=1) ∧
      fiveGram (chartTetraNormal (B f) a x)=fiveGram (nativeTetraNormal (S f) a)+x) :
    (∀ f u,0≤localLoss (physicalLocalSchur (S f) (B f) (actualFlag f) gamma) u) ∧
    (∀ f u,localLoss (physicalLocalSchur (S f) (B f) (actualFlag f) gamma) u=0 →
      ∃ p,u=nativeLocalMetric concreteNativeShape f p) := by
  have both := fun f => physical_local_loss_kernel f (S f) (hframe f) (hclose f) (B f) gamma (one f) (hB f)
  constructor
  · intro f
    rw [actual_native_flag_join f]
    exact (both f).1
  · intro f
    rw [actual_native_flag_join f]
    exact (both f).2

end
end LQG.Continuum.EPRLNativeFullChart

namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse Matrix
open scoped Matrix BigOperators Matrix.Norms.Operator
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- Test only the forty unpinned spin coordinates of the response on
    the five free rods. No identity for any of the 300 shape rows is used. -/
theorem spin_only_inverse (gamma:ℝ) (hg:gamma≠0)
    (Q:Fin 24→LocalQ)
    (localNonnegative:∀ f u,0≤localLoss (Q f) u)
    (localKernel:∀ f u,localLoss (Q f) u=0→∃ x,u=nativeLocalMetric concreteNativeShape f x)
    (spin:∀ q x (i:Fin 40),(sewnHessian q Q*ᵥnativePhysicalMetric q 0 x) (.inr (.inl i))=
      (Complex.I*(gamma:ℂ))*actualAreaDeficit q x i) :
    (∀ q,IsUnit (restrictHessian (sewnHessian q Q))) ∧
      ∃ C:ℝ,0<C ∧ ∀ q,‖(restrictHessian (sewnHessian q Q))⁻¹‖≤C := by
  have hgC : Complex.I*(gamma:ℂ)≠0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hg)
  have hker (q:Torus) (z:SpinShape)
      (hz:restrictHessian (sewnHessian q Q)*ᵥz=0) : z=0 := by
    have hL : negativeHermitian (restrictHessian (sewnHessian q Q)) z=0 := by
      simp [negativeHermitian,hz]
    have hfull := (restriction_loss_exact (sewnHessian q Q) z).trans hL
    obtain ⟨p,x,hx⟩ := actual_sewn_full_loss q Q
      (nativeLocalMetric concreteNativeShape) (zeroExtend z)
      localNonnegative localKernel (actual_concrete_tetra_injective q) hfull
    have hp : actualPinnedReadout q p=0 := by
      rw [← actual_sewn_pin_readout q (nativeLocalMetric concreteNativeShape)
        (native_local_chosen_Heron concreteNativeShape) p x, ← hx]
      rfl
    rw [actual_pinned_zero q p hp] at hx
    change zeroExtend z = nativePhysicalMetric q 0 x at hx
    have hres := (restriction_mulVec (sewnHessian q Q) z).trans hz
    rw [hx] at hres
    have hs : actualSource q x=0 := by
      funext k
      cases k with
      | inl i =>
        have hi := congrFun hres (Sum.inl i)
        change (sewnHessian q Q*ᵥnativePhysicalMetric q 0 x) (.inr (.inl i))=0 at hi
        rw [spin q x i] at hi
        exact (mul_eq_zero.mp hi).resolve_left hgC
      | inr j => rfl
    rw [actual_source_zero q x hs] at hx
    have hj : nativePhysicalMetric q 0 0=0 :=
      actual_sewn_metric_zero q (nativeLocalMetric concreteNativeShape)
        (native_local_metric_zero concreteNativeShape concreteNativeShape_zero)
    rw [hj] at hx
    exact congrArg restrict hx
  let A : Torus→Hessian := fun q=>restrictHessian (sewnHessian q Q)
  have hu (q:Torus) : IsUnit (A q) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y e
    apply sub_eq_zero.mp
    apply hker q
    change A q*ᵥ(x-y)=0
    rw [Matrix.mulVec_sub,e,sub_self]
  have hc : Continuous A := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply (Sum.inr j)).comp
      ((continuous_apply (Sum.inr i)).comp (continuous_sewn Q))
  have hcont : Continuous (fun q:Torus=>(A q)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have hd : (A q).det≠0 :=
      isUnit_iff_ne_zero.mp ((A q).isUnit_iff_isUnit_det.mp (hu q))
    have hi : ContinuousAt Ring.inverse (A q).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hd
    exact (continuousAt_matrix_inv (A q) hi).comp hc.continuousAt
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨hu,|B|+1,by positivity,?_⟩
  intro q
  exact (hB q (Set.mem_univ q)).trans (by linarith [le_abs_self B])

end
end LQG.Continuum.EPRLNativeSewnIncidence

namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse EPRLNativeFullChart
open Filter Matrix Finset
open scoped Topology Matrix BigOperators Matrix.Norms.Operator
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- Complex extension of the ten real first variations, in the hinge frame. -/
def localLogJet (g : ℝ) (q : Torus) (x : Rods) (r : Fin 40)
    (f : Fin 24) (i : Fin 10) (t : ℝ) : ℂ :=
  ∑ j : Fin 10, (opticalLocalRods q x f j / basePhase q (triBase (triInc f i))) *
    liveWedge g r f i j t

def nativeCost (g : ℝ) (r : Fin 40) : ℂ :=
  (Complex.I * (g:ℂ)) * (2 * (hingeArea r:ℂ) * (729/4096))

def localCoeff (q : Torus) (x : Rods) (f : Fin 24) (i : Fin 10) : ℂ :=
  ∑ j : Fin 10, (localWedgeCoeff f i j:ℂ) * opticalLocalRods q x f j /
    basePhase q (triBase (triInc f i))

theorem localLogJet_deriv (g : ℝ) (q : Torus) (x : Rods) (r : Fin 40)
    (f : Fin 24) (i : Fin 10) (h : globalSlot f (.inl i) = .inr (.inl r)) :
    HasDerivAt (localLogJet g q x r f i) (nativeCost g r * localCoeff q x f i) 0 := by
  unfold localLogJet localCoeff
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro j _
  apply ((liveWedge_jet g r f i j h).const_mul
    (opticalLocalRods q x f j / basePhase q (triBase (triInc f i)))).congr_deriv
  unfold nativeCost
  ring

/-- Exactly one pair of phases per incident tetrahedron-face, after
transport to the common hinge origin. No phase per optical coordinate. -/
def oneIncidence (g : ℝ) (q : Torus) (x : Rods) (r : Fin 40)
    (u : PhaseKey → ℝ → ℂ) (f : Fin 24) (i : Fin 10) : ℝ → ℂ :=
  twistLog (localLogJet g q x r f i) (u (phaseKey f i true)) (u (phaseKey f i false))

def liveRow (g : ℝ) (q : Torus) (x : Rods) (r : Fin 40)
    (u : PhaseKey → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ f : Fin 24, ∑ i : Fin 10, if globalSlot f (.inl i) = .inr (.inl r) then
    oneIncidence g q x r u f i t else 0

theorem liveRow_jet (g : ℝ) (q : Torus) (x : Rods) (r : Fin 40)
    (u : PhaseKey → ℝ → ℂ) (du : PhaseKey → ℂ)
    (hu : ∀ k, HasDerivAt (u k) (du k) 0) (hu0 : ∀ k, u k 0 = 1) :
    HasDerivAt (liveRow g q x r u) ((Complex.I*(g:ℂ))*actualAreaDeficit q x r) 0 := by
  let φ : PhaseKey → ℂ := fun k => 2 * du k
  let D := fun (f : Fin 24) (i : Fin 10) =>
    nativeCost g r * (if globalSlot f (.inl i) = .inr (.inl r) then localCoeff q x f i else 0)
      + (if globalSlot f (.inl i) = .inr (.inl r) then
        φ (phaseKey f i true) - φ (phaseKey f i false) else 0)
  have hd : HasDerivAt (liveRow g q x r u) (∑ f, ∑ i, D f i) 0 := by
    unfold liveRow
    apply HasDerivAt.fun_sum
    intro f _
    apply HasDerivAt.fun_sum
    intro i _
    by_cases h : globalSlot f (.inl i) = .inr (.inl r)
    · simp only [D, ite_eq_left h]
      exact twistLog_jet (localLogJet_deriv g q x r f i h)
        (hu _) (hu _) (hu0 _) (hu0 _)
    · simp only [D, ite_eq_right h,mul_zero,add_zero]
      exact hasDerivAt_const _ _
  apply hd.congr_deriv
  unfold D localCoeff
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [actual_phase_cancellation r φ, add_zero, actual_optical_geometric_rows]
  unfold actualAreaDeficit nativeCost
  ring

theorem forty_native_spin_rows (g : ℝ) (q : Torus) (x : Rods) :
    (fun r : Fin 40 => deriv (liveRow g q x r (fun _ _ => 1)) 0) =
      fun r => (Complex.I*(g:ℂ))*actualAreaDeficit q x r := by
  funext r
  exact (liveRow_jet g q x r (fun _ _ => 1) (fun _ => 0)
    (fun _ => hasDerivAt_const _ _) (fun _ => rfl)).deriv

theorem liveRow_separates (g : ℝ) (hg : g ≠ 0) (q : Torus) (x : Rods)
    (h : ∀ r, deriv (liveRow g q x r (fun _ _ => 1)) 0 = 0) : x = 0 := by
  apply actual_source_zero q
  funext i
  cases i with
  | inl r =>
    have e := (congrFun (forty_native_spin_rows g q x) r).symm.trans (h r)
    exact (mul_eq_zero.mp e).resolve_left
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hg))
  | inr _ => rfl

open LQG.SpinFoam EPRLNativeCommonCoherentLift

/-- Apply the same cancellation to physical normalized Hopf lifts.
The choice on each physical key is completely free. -/
theorem live_physical_rows (g : ℝ) (q : Torus) (x : Rods) (r : Fin 40)
    (A : PhaseKey → ℝ → Spinor) (u₀ : PhaseKey → Spinor)
    (hU : ∀ k, sizeSq (u₀ k) = 1)
    (hA : ∀ k, ContDiffAt ℝ 2 (A k) 0)
    (hA0 : ∀ k, A k 0 = u₀ k)
    (hAU : ∀ k, ∀ᶠ t in 𝓝 0, sizeSq (A k t) = 1) :
    HasDerivAt (liveRow g q x r (fun k => referencePhaseCurve (A k) (u₀ k)))
      ((Complex.I*(g:ℂ))*actualAreaDeficit q x r) 0 := by
  have h := actual_physical_key_dual_jet A u₀ hU hA hA0 hAU
  exact liveRow_jet g q x r _ (fun k => deriv (referencePhaseCurve (A k) (u₀ k)) 0)
    (fun k => (h k).2.2.1) (fun k => (h k).1)

/-- A local chart compatibility condition before taking the outer derivative.
Only equality of first jets at zero is needed. The two sides are a raw
spin measurement on a single local Schur chart and its expression in
the common normalized hinge frame. -/
def LocalAgreement (g : ℝ) (Q : Fin 24 → LocalQ) : Prop :=
  ∀ (q : Torus) (x : Rods) (r : Fin 40),
    ∃ (u : PhaseKey → ℝ → ℂ) (du : PhaseKey → ℂ),
      (∀ k, HasDerivAt (u k) (du k) 0) ∧ (∀ k, u k 0 = 1) ∧
      ∀ f i, globalSlot f (.inl i) = .inr (.inl r) →
        HasDerivAt (oneIncidence g q x r u f i)
          ((Q f *ᵥ nativeLocalMetric concreteNativeShape f (opticalLocalRods q x f)) (.inl i) /
            basePhase q (triBase (triInc f i))) 0

/-- No hShape. This theorem discharges the global spin-row input using
only the local same-chart identification. -/
theorem identify_sewn_rows (g : ℝ) (Q : Fin 24 → LocalQ) (link : LocalAgreement g Q)
    (q : Torus) (x : Rods) (r : Fin 40) :
    (sewnHessian q Q *ᵥ nativePhysicalMetric q 0 x) (.inr (.inl r)) =
      (Complex.I*(g:ℂ))*actualAreaDeficit q x r := by
  obtain ⟨u,du,hu,hu0,hl⟩ := link q x r
  refine actual_sewn_spin_with_phase g q x Q
    (actual_optical_forward_pullback q x) r (fun k => 2 * du k) ?_
  intro f i h
  exact (hl f i h).unique (twistLog_jet (localLogJet_deriv g q x r f i h)
    (hu (phaseKey f i true)) (hu (phaseKey f i false)) (hu0 _) (hu0 _))

/-- Assemble the physical Schur inverse from a common-chart first jet.
The identification with a separately specified chart is explicit. -/
theorem spin_inverse_of_agreement (g : ℝ) (hg : g ≠ 0) (Q : Fin 24 → LocalQ)
    (nn : ∀ f u, 0 ≤ localLoss (Q f) u)
    (ker : ∀ f u, localLoss (Q f) u = 0 → ∃ x, u = nativeLocalMetric concreteNativeShape f x)
    (link : LocalAgreement g Q) :
    (∀ q, IsUnit (restrictHessian (sewnHessian q Q))) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ q, ‖(restrictHessian (sewnHessian q Q))⁻¹‖ ≤ C :=
  spin_only_inverse g hg Q nn ker (identify_sewn_rows g Q link)

#print axioms liveWedge_jet
#print axioms forty_native_spin_rows
#print axioms live_physical_rows
#print axioms spin_inverse_of_agreement
end
end LQG.Continuum.EPRLNativeSewnIncidence
