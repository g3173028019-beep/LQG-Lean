import LQG.Continuum.EPRLNativeSmoothEigenPhase
import LQG.Continuum.EPRLNativeSelectedRatio
import LQG.Continuum.EPRLOriginalAlignmentTangent

/-! Smooth genuine original local coherent critical-face chart.
The actual moving frame is supplied by the metric construction; the
simple original Gram eigenprojector chooses the reference ray, and
the two normalized coherent endpoints preserve its reference phases.
The original saturation and stationary CP1 equations are recovered. -/
namespace LQG.Continuum.EPRLNativeSmoothCriticalChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeGramDefect
open LQG.Continuum.EPRLNativeEigenprojector
open LQG.Continuum.EPRLNativeSelectedRatio
open LQG.Continuum.EPRLOriginalRealLoss
open LQG.Continuum.EPRLOriginalAlignmentTangent
open LQG.Continuum.EPRLOriginalSpinAction (dualBack dualBack_physical)
open Complex Filter Matrix
open scoped Topology Matrix ComplexConjugate
set_option maxHeartbeats 400000

structure SmoothFaceChart (X Y:ℝ→Frame) (q:ℝ→ℝ) (z0 xi0 eta0:Spinor) where
  z : ℝ→Spinor
  xi : ℝ→Spinor
  eta : ℝ→Spinor
  z_base : z 0=z0
  xi_base : xi 0=xi0
  eta_base : eta 0=eta0
  z_smooth : ContDiffAt ℝ 2 z 0
  xi_smooth : ContDiffAt ℝ 2 xi 0
  eta_smooth : ContDiffAt ℝ 2 eta 0
  critical : ∀ᶠ t in 𝓝 0,z t≠(0,0) ∧ sizeSq (xi t)=1 ∧ sizeSq (eta t)=1 ∧
    lorentzRatio (X t) (Y t) (z t) (xi t) (eta t)=1 ∧
    (∀ w,tangentGap (X t) (Y t) (z t) w=0) ∧ relativeRatio (X t) (Y t) (z t)=q t

/-- Construct the genuine smooth original critical face for the
actual certified simple relative Gram ratio. Both coherent phases and
the common CP1 ray agree with the selected original reference. -/
theorem actual_smooth_eigenray_chart {X Y:ℝ→Frame} {q:ℝ→ℝ}
    (hX:∀ a b,ContDiffAt ℝ 2 (fun t=>(X t).val a b) 0)
    (hY:∀ a b,ContDiffAt ℝ 2 (fun t=>(Y t).val a b) 0)
    (hq:ContDiffAt ℝ 2 q 0)
    (hchar:∀ᶠ t in 𝓝 0,0<q t ∧ q t≠1 ∧ (boostGram ((X t)⁻¹*(Y t))).trace=(q t:ℂ)+(q t:ℂ)⁻¹)
    (z0 xi0 eta0:Spinor) (hz0:z0≠(0,0)) (hu:sizeSq xi0=1) (hv:sizeSq eta0=1)
    (hsat:lorentzRatio (X 0) (Y 0) z0 xi0 eta0=1)
    (hgrad:∀ w,tangentGap (X 0) (Y 0) z0 w=0)
    (hbase:q 0=relativeRatio (X 0) (Y 0) z0) :
    Nonempty (SmoothFaceChart X Y q z0 xi0 eta0) := by
  let H : ℝ→Mat2:=fun t=>boostGram ((X t)⁻¹*(Y t))
  let v0:=transport (X 0) z0
  let v : ℝ→Spinor:=fun t=>eigenLift (H t) (q t) (q 0) v0
  have hq0 : 0<q 0 ∧ q 0≠1 ∧ (boostGram ((X 0)⁻¹*(Y 0))).trace=(q 0:ℂ)+(q 0:ℂ)⁻¹ :=
    hchar.self_of_nhds
  have hv0n:v0≠(0,0):=transport_ne_zero _ hz0
  have hEig0:act (H 0) v0=scale (q 0:ℂ) v0 := by
    rw [hbase];exact gradient_boost_eigen hz0 hgrad
  have hv0 : v 0=v0:=actual_eigenLift_base (H 0) _ hq0.1 hq0.2.1 v0 hEig0
  have hvs : ContDiffAt ℝ 2 v 0 := eigenLift_C2 hX hY hq hq0.1 (q 0) v0
  let z : ℝ→Spinor:=fun t=>transport (X t)⁻¹ (v t)
  have hz : ContDiffAt ℝ 2 z 0 := transported_smooth (inverse_frame_C2 hX) hvs
  have hzt : ∀ t,transport (X t) (z t)=v t := by
    intro t;unfold z
    rw [←transport_mul_frame,inv_mul_cancel]
    apply Prod.ext <;> simp [transport]
  have hzb : z 0=z0 := by
    unfold z
    rw [hv0]
    unfold v0
    rw [←transport_mul_frame,mul_inv_cancel]
    apply Prod.ext <;> simp [transport]
  have hzN:z 0≠(0,0) := by rw [hzb]; exact hz0
  have hXz:=transported_smooth hX hz
  have hYz:=transported_smooth hY hz
  obtain ⟨halA,halB⟩ := (saturated_iff_aligned (X 0) (Y 0) hz0 hu hv).mp hsat
  have ha0:∃ c:ℂ,xi0=scale c (transport (X 0) (z 0)) := by rwa [hzb]
  have hb0:∃ c:ℂ,antipode eta0=scale c (transport (Y 0) (z 0)) := by rwa [hzb]
  obtain ⟨hxi0,hxiS,hxiA⟩:=constant_phase_aligned hXz (transport_ne_zero _ hzN) xi0 hu ha0
  obtain ⟨heta0,hetaS,hetaA⟩:=constant_phase_aligned hYz (transport_ne_zero _ hzN) (antipode eta0)
    ((sizeSq_antipode _).trans hv) hb0
  let xi : ℝ→Spinor:=fun t=>alignedUnit (transport (X t) (z t)) xi0
  let χ : ℝ→Spinor:=fun t=>alignedUnit (transport (Y t) (z t)) (antipode eta0)
  let eta : ℝ→Spinor:=fun t=>dualBack (χ t)
  have hEtaS : ContDiffAt ℝ 2 eta 0 :=
    (Complex.conjCLE.contDiff.contDiffAt.comp 0 hetaS.snd).prodMk
      ((Complex.conjCLE.contDiff.contDiffAt.comp 0 hetaS.fst).neg)
  have hEtaB : eta 0=eta0 := by
    unfold eta χ
    rw [heta0]
    simp [dualBack,antipode]
  refine ⟨⟨z,xi,eta,hzb,hxi0,hEtaB,hz,hxiS,hEtaS,?_⟩⟩
  filter_upwards [hz.continuousAt.eventually_ne hzN,hchar,hxiA,hetaA] with t hzt0 ht htX htY
  have hEig : act (H t) (transport (X t) (z t))=scale (q t:ℂ) (transport (X t) (z t)) := by
    rw [hzt t]
    exact actual_eigenLift_eigen (H t) (boostGram_det _) (q t) (q 0) ht.1 ht.2.2 v0
  obtain ⟨hRatio,hAngular⟩ := stationary_from_eigen hzt0 ht.1 hEig
  have hetaUnit : sizeSq (eta t)=1 := by
    rw [←sizeSq_antipode,show antipode (eta t)=χ t from dualBack_physical _,htY.1]
  have hSat : lorentzRatio (X t) (Y t) (z t) (xi t) (eta t)=1 := by
    apply (saturated_iff_aligned _ _ hzt0 htX.1 hetaUnit).2
    exact ⟨htX.2,by simpa only [eta,dualBack_physical] using htY.2⟩
  exact ⟨hzt0,htX.1,hetaUnit,hSat,hAngular,hRatio⟩

/-- Actual reference noncollapsed branch chosen by the original
stationary ray. Its signed arcosh ratio determines a smooth genuine
critical face chart for the prescribed true moving frames. -/
theorem actual_smooth_critical_chart {X Y:ℝ→Frame}
    (hX:∀ a b,ContDiffAt ℝ 2 (fun t=>(X t).val a b) 0)
    (hY:∀ a b,ContDiffAt ℝ 2 (fun t=>(Y t).val a b) 0)
    (hc0:1<coshBetween (X 0) (Y 0))
    (z0 xi0 eta0:Spinor) (hz0:z0≠(0,0)) (hu:sizeSq xi0=1) (hv:sizeSq eta0=1)
    (hsat:lorentzRatio (X 0) (Y 0) z0 xi0 eta0=1)
    (hgrad:∀ w,tangentGap (X 0) (Y 0) z0 w=0) :
    let q0:=relativeRatio (X 0) (Y 0) z0
    let q:ℝ→ℝ:=fun t=>actualSelectedRatio q0 (X t) (Y t)
    ContDiffAt ℝ 2 q 0 ∧ Nonempty (SmoothFaceChart X Y q z0 xi0 eta0) := by
  let q0:=relativeRatio (X 0) (Y 0) z0
  let q:ℝ→ℝ:=fun t=>actualSelectedRatio q0 (X t) (Y t)
  have hp:0<q0:=div_pos (sizeSq_pos (transport_ne_zero _ hz0)) (sizeSq_pos (transport_ne_zero _ hz0))
  have hEig:=gradient_boost_eigen hz0 hgrad
  change act (boostGram ((X 0)⁻¹*(Y 0))) (transport (X 0) z0)=scale (q0:ℂ) (transport (X 0) z0) at hEig
  have hh:=characteristic_at_spinor _ (transport_ne_zero _ hz0) _ hEig
  rw [boostGram_det] at hh
  have hpC:(q0:ℂ)≠0:=by exact_mod_cast hp.ne'
  have hTrace:(boostGram ((X 0)⁻¹*(Y 0))).trace=(q0:ℂ)+(q0:ℂ)⁻¹ := by
    field_simp [hpC];linear_combination -hh
  have hbase:coshBetween (X 0) (Y 0)=Real.cosh (Real.log q0) := by
    unfold coshBetween
    rw [hTrace,←Complex.ofReal_inv,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,
      Real.cosh_eq,Real.exp_log hp,Real.exp_neg,Real.exp_log hp]
  obtain ⟨hq0,hqs,hchar⟩:=actual_selected_ratio_chart hX hY q0 hp hc0 hbase
  exact ⟨hqs,actual_smooth_eigenray_chart hX hY hqs (hchar.mono (fun t ht=>⟨ht.1,ht.2.1,ht.2.2.1⟩)) z0 xi0 eta0 hz0 hu hv hsat hgrad hq0⟩

#print axioms actual_smooth_eigenray_chart
#print axioms actual_smooth_critical_chart
end
end LQG.Continuum.EPRLNativeSmoothCriticalChart
