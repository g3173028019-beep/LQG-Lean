import LQG.Continuum.EPRLOriginalRealLoss
import LQG.SpinFoam.VertexHessianRows
import LQG.SpinFoam.ProjectiveStationarity

namespace LQG.Continuum.EPRLOriginalAngularLinearization
noncomputable section
set_option maxHeartbeats 600000
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLOriginalRealLoss
open Complex Filter
open scoped Topology

/-- The actual normalized unit-doubled-spin directional log is
interpolated by the positive continuous geometric doubled area 2*j.
The derivative is taken on the real original CP1 probe, not an
independent placeholder gap. -/
def originalAngularProbe (gamma j:ℝ) (X Y:Frame) (z xi eta w:Spinor) : ℝ :=
  let K := directionalWedge 1 (gamma/2) X Y z w xi eta
  (deriv (fun s=> (2*j) • Complex.log (K s/K 0)) 0).im

theorem aligned_originalAngularProbe (gamma j:ℝ) (X Y:Frame)
    (z xi eta w:Spinor) (hz:z≠(0,0)) (hu:sizeSq xi=1) (hv:sizeSq eta=1)
    (sat:lorentzRatio X Y z xi eta=1) :
    originalAngularProbe gamma j X Y z xi eta w =
      2*j*spinPhaseSlope 1 (gamma/2) (tangentGap X Y z w) := by
  let K := directionalWedge 1 (gamma/2) X Y z w xi eta
  let d := tangentGap X Y z w
  obtain ⟨ha,hb⟩:=(saturated_iff_aligned X Y hz hu hv).mp sat
  have hk0 : K 0≠0 := by
    have hm := coherentKernel_normSq 1 (gamma/2) (transport X z) (transport Y z) xi eta
    rw [show wedgeRatio (transport X z) (transport Y z) xi eta=1 from sat,one_pow] at hm
    intro h
    have hh : normSq (K 0)=1 := by simpa [K,directionalWedge] using hm
    rw [h] at hh
    simp at hh
  have hK := full_wedge_tangent 0 (gamma/2) (transport X w) (transport Y w)
    (transport_ne_zero X hz) (transport_ne_zero Y hz) ha hb
  have hK' : HasDerivAt K (K 0*(I*(spinPhaseSlope 1 (gamma/2) d:ℝ))) 0 := by
    have hK0 : K 0=coherentKernel 1 (gamma/2) (transport X z) (transport Y z) xi eta := by
      simp [K,directionalWedge]
    rw [hK0]
    change HasDerivAt (fun s=>coherentKernel 1 (gamma/2) (transport X (spinLine z w s))
      (transport Y (spinLine z w s)) xi eta) _ 0
    simp_rw [transport_spinLine]
    exact hK
  have hLog := (hK'.div_const (K 0)).clog_real (by rw [div_self hk0];exact one_mem_slitPlane)
  have hLog' : HasDerivAt (fun s=>Complex.log (K s/K 0))
      (I*(spinPhaseSlope 1 (gamma/2) d:ℝ)) 0 := by
    apply hLog.congr_deriv
    field_simp [hk0]
  have hW := hLog'.const_smul (2*j)
  change (deriv (fun s=>(2*j) • Complex.log (K s/K 0)) 0).im=_
  have hdW := hW.deriv
  change deriv (fun s=>(2*j) • Complex.log (K s/K 0)) 0 = _ at hdW
  rw [hdW]
  simp [Complex.real_smul,Complex.mul_im,Complex.mul_re,d]

theorem covSlope_curve_smooth {a b:ℝ→Spinor}
    (ha:ContDiffAt ℝ 2 a 0) (hb:ContDiffAt ℝ 2 b 0) (hn:a 0≠(0,0)):
    ContDiffAt ℝ 2 (fun t=>covSlope (a t) (b t)) 0 := by
  have hH : ContDiffAt ℝ 2 (fun t=>herm (a t) (b t)) 0 := by
    unfold herm
    exact ((Complex.conjCLE.contDiff.contDiffAt.comp 0 ha.fst).mul hb.fst).add
      ((Complex.conjCLE.contDiff.contDiffAt.comp 0 ha.snd).mul hb.snd)
  have hS : ContDiffAt ℝ 2 (fun t=>(sizeSq (a t):ℂ)) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp 0 (spin_size_smooth ha)
  change ContDiffAt ℝ 2 (fun t=>herm (a t) (b t)/(sizeSq (a t):ℂ)) 0
  simp_rw [div_eq_mul_inv]
  exact hH.mul (hS.inv (by exact_mod_cast (sizeSq_pos hn).ne'))

theorem tangent_gap_curve_smooth {X Y:ℝ→Frame} {z:ℝ→Spinor} (w:Spinor)
    (hX:∀ i j,ContDiffAt ℝ 2 (fun t=>(X t).val i j) 0)
    (hY:∀ i j,ContDiffAt ℝ 2 (fun t=>(Y t).val i j) 0)
    (hz:ContDiffAt ℝ 2 z 0) (hn:z 0≠(0,0)) :
    ContDiffAt ℝ 2 (fun t=>tangentGap (X t) (Y t) (z t) w) 0 := by
  unfold tangentGap
  exact (covSlope_curve_smooth (transported_smooth hY hz)
    (transported_smooth hY (contDiffAt_const (c:=w))) (transport_ne_zero _ hn)).sub
    (covSlope_curve_smooth (transported_smooth hX hz)
      (transported_smooth hX (contDiffAt_const (c:=w))) (transport_ne_zero _ hn))

/-- Literal differential of the original angular equation on the
actual aligned curve. The original normalized wedge derivative and
its real-positive spin-dependent two-probe matrix are reused. -/
theorem actual_aligned_angular_linearization (gamma:ℝ)
    {j:ℝ→ℝ} {X Y:ℝ→Frame} {z xi eta:ℝ→Spinor}
    (hj:ContDiffAt ℝ 2 j 0) (hj0:0<j 0)
    (hX:∀ i k,ContDiffAt ℝ 2 (fun t=>(X t).val i k) 0)
    (hY:∀ i k,ContDiffAt ℝ 2 (fun t=>(Y t).val i k) 0)
    (hz:ContDiffAt ℝ 2 z 0) (hn:z 0≠(0,0))
    (hux:∀ᶠ t in 𝓝 0,sizeSq (xi t)=1)
    (huy:∀ᶠ t in 𝓝 0,sizeSq (eta t)=1)
    (hsat:∀ᶠ t in 𝓝 0,lorentzRatio (X t) (Y t) (z t) (xi t) (eta t)=1)
    (hcrit:∀ w,tangentGap (X 0) (Y 0) (z 0) w=0)
    (hMixed:∀ w,deriv (fun t=>originalAngularProbe gamma (j t) (X t) (Y t) (z t) (xi t) (eta t) w) 0=0) :
    ∀ w,deriv (fun t=>tangentGap (X t) (Y t) (z t) w) 0=0 := by
  have hphase (w:Spinor) :
      spinPhaseSlope 1 (gamma/2) (deriv (fun t=>tangentGap (X t) (Y t) (z t) w) 0)=0 := by
    let d:=fun t=>tangentGap (X t) (Y t) (z t) w
    have hd : HasDerivAt d (deriv d 0) 0:=
      ((tangent_gap_curve_smooth w hX hY hz hn).differentiableAt (by norm_num)).hasDerivAt
    have he : (fun t=>originalAngularProbe gamma (j t) (X t) (Y t) (z t) (xi t) (eta t) w)=ᶠ[𝓝 0]
        (fun t=>2*j t*spinPhaseSlope 1 (gamma/2) (d t)) := by
      filter_upwards [hz.continuousAt.eventually_ne hn,hux,huy,hsat] with t ht hU hV hS
      exact aligned_originalAngularProbe gamma _ _ _ _ _ _ w ht hU hV hS
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd
    have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd
    have hSlope : HasDerivAt (fun t=>spinPhaseSlope 1 (gamma/2) (d t))
        (spinPhaseSlope 1 (gamma/2) (deriv d 0)) 0 := by
      unfold spinPhaseSlope
      have hh := ((hi.const_mul (1:ℝ)).add (hr.const_mul (2*(gamma/2))))
      convert hh using 1 <;> simp
      funext t
      rfl
    have hj' := ((hj.differentiableAt (by decide)).hasDerivAt.const_mul 2)
    have hProd := hj'.mul hSlope
    have hD := hProd.deriv
    have hd0 : d 0=0 := hcrit w
    have hm := hMixed w
    rw [he.deriv_eq] at hm
    change deriv (fun t=>2*j t*spinPhaseSlope 1 (gamma/2) (d t)) 0=0 at hm
    change deriv (fun t=>2*j t*spinPhaseSlope 1 (gamma/2) (d t)) 0 = _ at hD
    rw [hD] at hm
    have hzPhase : spinPhaseSlope 1 (gamma/2) (d 0)=0 := by simp [hd0,spinPhaseSlope]
    rw [hzPhase,mul_zero,zero_add] at hm
    have hNZ:2*j 0≠0:=by positivity
    exact (mul_eq_zero.mp hm).resolve_left hNZ
  intro w
  let d:=fun t=>tangentGap (X t) (Y t) (z t) w
  have hd : HasDerivAt d (deriv d 0) 0:=
      ((tangent_gap_curve_smooth w hX hY hz hn).differentiableAt (by norm_num)).hasDerivAt
  have hIw : (fun t=>tangentGap (X t) (Y t) (z t) (scale I w))=fun t=>I*d t :=
    funext (fun t=>tangentGap_scale _ _ _ _ _)
  have hD := (hd.const_mul I).deriv
  have hp:=hphase (scale I w)
  rw [hIw,hD] at hp
  exact phase_tests_separate 0 (gamma/2) (deriv d 0) (hphase w) hp

#print axioms aligned_originalAngularProbe
#print axioms actual_aligned_angular_linearization
end
end LQG.Continuum.EPRLOriginalAngularLinearization
