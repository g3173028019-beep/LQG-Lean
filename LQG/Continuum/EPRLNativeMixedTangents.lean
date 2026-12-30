import LQG.Continuum.EPRLOriginalMixedProbe
import LQG.Continuum.EPRLNativeFullRealLoss
import LQG.Continuum.EPRLOriginalAlignmentTangent

namespace LQG.Continuum.EPRLNativeMixedTangents
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLOriginalRealLoss
open LQG.Continuum.EPRLOriginalAlignmentTangent
open LQG.Continuum.EPRLOriginalAngularLinearization
open LQG.Continuum.EPRLOriginalGroupLinearization
open LQG.Continuum.EPRLOriginalMixedProbe
open LQG.Continuum.EPRLOriginalSpinAction (dualBack dualBack_physical)
open Complex Filter
open scoped Topology BigOperators ComplexConjugate

variable {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf} (V:VertexVariation R)

def frontAligned (e:Face) (t:ℝ):Spinor := alignedUnit (V.endA e t) (V.front e t)
def backAligned (e:Face) (t:ℝ):Spinor := dualBack (alignedUnit (V.endB e t) (antipode (V.back e t)))

theorem dualBack_deriv {a:ℝ→Spinor} {d:Spinor} (h:HasDerivAt a d 0) :
    HasDerivAt (fun t=>dualBack (a t)) (dualBack d) 0 := by
  have h1:=Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 h.snd
  have h2:=(Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 h.fst).neg
  exact h1.prodMk h2

theorem front_alignment (e:Face) (h:V.alignTangent e) :
    frontAligned V e 0=V.front e 0 ∧ HasDerivAt (frontAligned V e) (deriv (V.front e) 0) 0 ∧
    ∀ᶠ t in 𝓝 0,sizeSq (frontAligned V e t)=1 ∧ ∃ c:ℂ,frontAligned V e t=scale c (V.endA e t) := by
  exact actual_alignment_tangent_retract (transported_smooth (V.frameSmooth e.val.1) (V.raySmooth e))
    (V.frontSmooth e) (V.wedge_data e).1 (V.unitFront e) (V.wedge_data e).2.2.1 h.1

theorem back_alignment (e:Face) (h:V.alignTangent e) :
    backAligned V e 0=V.back e 0 ∧ HasDerivAt (backAligned V e) (deriv (V.back e) 0) 0 ∧
    ∀ᶠ t in 𝓝 0,sizeSq (backAligned V e t)=1 ∧ ∃ c:ℂ,antipode (backAligned V e t)=scale c (V.endB e t) := by
  let chi:=fun t=>antipode (V.back e t)
  let chiA:=fun t=>alignedUnit (V.endB e t) (chi t)
  have hu : ∀ᶠ t in 𝓝 0,sizeSq (chi t)=1 := (V.unitBack e).mono (fun t ht=>(sizeSq_antipode _).trans ht)
  obtain ⟨h0,hD,hM⟩ := actual_alignment_tangent_retract
    (transported_smooth (V.frameSmooth e.val.2) (V.raySmooth e)) (antipode_smooth (V.backSmooth e))
    (V.wedge_data e).2.1 hu (V.wedge_data e).2.2.2 h.2
  change chiA 0=chi 0 at h0
  have hD':HasDerivAt chiA (deriv chi 0) 0:=hD
  have hh:=dualBack_deriv hD'
  have hc:HasDerivAt chi (deriv chi 0) 0:=((antipode_smooth (V.backSmooth e)).differentiableAt (by norm_num)).hasDerivAt
  have hback : (fun t=>dualBack (chi t))=V.back e := by funext t; simp [chi,dualBack,antipode]
  have hd:=dualBack_deriv hc
  rw [hback] at hd
  refine ⟨?_,hh.congr_deriv hd.deriv.symm,?_⟩
  · change dualBack (chiA 0)=_
    rw [h0]
    simp [chi,dualBack,antipode]
  · filter_upwards [hM] with t ht
    change sizeSq (chiA t)=1 ∧ _ at ht
    change sizeSq (dualBack (chiA t))=1 ∧ ∃ c:ℂ,antipode (dualBack (chiA t))=scale c (V.endB e t)
    rw [dualBack_physical]
    exact ⟨(sizeSq_antipode _).symm.trans (by rw [dualBack_physical]; exact ht.1),ht.2⟩

theorem aligned_ratio (e:Face) (h:V.alignTangent e) :
    ∀ᶠ t in 𝓝 0,lorentzRatio (V.frames e.val.1 t) (V.frames e.val.2 t)
      (V.rays e t) (frontAligned V e t) (backAligned V e t)=1 := by
  filter_upwards [(front_alignment V e h).2.2,(back_alignment V e h).2.2,
    (V.raySmooth e).continuousAt.eventually_ne (V.ray_nonzero e)] with t hA hB hz
  exact (saturated_iff_aligned _ _ hz hA.1 hB.1).2 ⟨hA.2,hB.2⟩

def nativeProbeData (e:Face) (a b:ℝ→Spinor) (x y:ℝ→Spinor) (t:ℝ):ProbeData :=
  (V.spin e t,((V.endA e t,V.endB e t),(x t,y t)),((a t,b t),(0,0)))

theorem native_probe_nonzero (gamma:ℝ) (e:Face) :
    actualKernel gamma ((V.endA e 0,V.endB e 0),(V.front e 0,V.back e 0))≠0 := by
  have hm:=coherentKernel_normSq 1 (gamma/2) (V.endA e 0) (V.endB e 0) (V.front e 0) (V.back e 0)
  rw [show wedgeRatio (V.endA e 0) (V.endB e 0) (V.front e 0) (V.back e 0)=1 from V.ref_saturated e,one_pow] at hm
  intro hz
  change coherentKernel 1 (gamma/2) (V.endA e 0) (V.endB e 0) (V.front e 0) (V.back e 0)=0 at hz
  rw [hz,normSq_zero] at hm
  norm_num at hm

/-- A null real-loss tangent of the original native wedge is replaced
by the actual nearby aligned endpoints, without changing ANY original
mixed probe derivative. Group/ray, physical area and true directional
probe velocities are unchanged. -/
theorem native_aligned_probe_transfer (gamma:ℝ) (e:Face) (h:V.alignTangent e)
    (a b:ℝ→Spinor) (ha:DifferentiableAt ℝ a 0) (hb:DifferentiableAt ℝ b 0):
    deriv (fun t=>probeFormula gamma (nativeProbeData V e a b (V.front e) (V.back e) t)) 0 =
    deriv (fun t=>probeFormula gamma (nativeProbeData V e a b (frontAligned V e) (backAligned V e) t)) 0 := by
  let D:=nativeProbeData V e a b (V.front e) (V.back e)
  let E:=nativeProbeData V e a b (frontAligned V e) (backAligned V e)
  have hA:=((transported_smooth (V.frameSmooth e.val.1) (V.raySmooth e)).differentiableAt (by norm_num)).hasDerivAt
  have hB:=((transported_smooth (V.frameSmooth e.val.2) (V.raySmooth e)).differentiableAt (by norm_num)).hasDerivAt
  have hJ:=((V.spinSmooth e).differentiableAt (by norm_num)).hasDerivAt
  have hX:=((V.frontSmooth e).differentiableAt (by norm_num)).hasDerivAt
  have hY:=((V.backSmooth e).differentiableAt (by norm_num)).hasDerivAt
  have hW:HasDerivAt (fun t=>((a t,b t),((0:Spinor),(0:Spinor)))) ((deriv a 0,deriv b 0),(0,0)) 0 :=
    (ha.hasDerivAt.prodMk hb.hasDerivAt).prodMk (hasDerivAt_const _ _)
  have hD:=hJ.prodMk (((hA.prodMk hB).prodMk (hX.prodMk hY)).prodMk hW)
  have hE:=hJ.prodMk (((hA.prodMk hB).prodMk ((front_alignment V e h).2.1.prodMk
    (back_alignment V e h).2.1)).prodMk hW)
  have h0:E 0=D 0:=by simp [E,D,nativeProbeData,(front_alignment V e h).1,(back_alignment V e h).1]
  exact probe_first_jet_transfer gamma h0 hD hE (V.wedge_data e).1 (V.wedge_data e).2.1 (native_probe_nonzero V gamma e)

/-- Original mixed CP1 stationarity and real-loss zero yield the
literal differentiated original transported angular equality. -/
theorem native_angular_radical (gamma:ℝ) (e:Face) (h:V.alignTangent e)
    (mixed:∀ w,deriv (fun t=>originalAngularProbe gamma (V.spin e t) (V.frames e.val.1 t)
      (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t) w) 0=0) :
    ∀ w,deriv (fun t=>tangentGap (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t) w) 0=0 := by
  apply actual_aligned_angular_linearization gamma (V.spinSmooth e) (V.spin_positive e)
    (V.frameSmooth e.val.1) (V.frameSmooth e.val.2) (V.raySmooth e) (V.ray_nonzero e)
    ((front_alignment V e h).2.2.mono (fun t ht=>ht.1)) ((back_alignment V e h).2.2.mono (fun t ht=>ht.1))
    (aligned_ratio V e h)
  · intro w
    rw [V.frames0,V.frames0,V.rays0]
    exact R.angular e w
  · intro w
    let a:=fun t=>transport (V.frames e.val.1 t) w
    let b:=fun t=>transport (V.frames e.val.2 t) w
    have ha:=((transported_smooth (V.frameSmooth e.val.1) (contDiffAt_const (c:=w))).differentiableAt (by norm_num))
    have hb:=((transported_smooth (V.frameSmooth e.val.2) (contDiffAt_const (c:=w))).differentiableAt (by norm_num))
    have hn:∀ᶠ t in 𝓝 0,V.rays e t≠(0,0):=(V.raySmooth e).continuousAt.eventually_ne (V.ray_nonzero e)
    let K:=fun t=>actualKernel gamma ((V.endA e t,V.endB e t),(V.front e t,V.back e t))
    let KA:=fun t=>actualKernel gamma ((V.endA e t,V.endB e t),(frontAligned V e t,backAligned V e t))
    have hEnds:ContinuousAt (fun t=>((V.endA e t,V.endB e t),(V.front e t,V.back e t))) 0 :=
      (( (transported_smooth (V.frameSmooth e.val.1) (V.raySmooth e)).continuousAt.prodMk
         (transported_smooth (V.frameSmooth e.val.2) (V.raySmooth e)).continuousAt).prodMk
        ((V.frontSmooth e).continuousAt.prodMk (V.backSmooth e).continuousAt))
    have hEndsA:ContinuousAt (fun t=>((V.endA e t,V.endB e t),(frontAligned V e t,backAligned V e t))) 0 :=
      (( (transported_smooth (V.frameSmooth e.val.1) (V.raySmooth e)).continuousAt.prodMk
         (transported_smooth (V.frameSmooth e.val.2) (V.raySmooth e)).continuousAt).prodMk
        ((front_alignment V e h).2.1.continuousAt.prodMk (back_alignment V e h).2.1.continuousAt))
    have hK:ContinuousAt K 0 := (actualKernel_smooth gamma _ (V.wedge_data e).1 (V.wedge_data e).2.1).continuousAt.comp hEnds
    have hKA:ContinuousAt KA 0 := (actualKernel_smooth gamma _ (V.wedge_data e).1 (V.wedge_data e).2.1).continuousAt.comp hEndsA
    have hK0:K 0≠0:=native_probe_nonzero V gamma e
    have hKA0:KA 0≠0:=by simpa [KA,K,(front_alignment V e h).1,(back_alignment V e h).1] using hK0
    have hOrig : (fun t=>originalAngularProbe gamma (V.spin e t) (V.frames e.val.1 t)
      (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t) w) =ᶠ[𝓝 0]
      (fun t=>probeFormula gamma (nativeProbeData V e a b (V.front e) (V.back e) t)) := by
      filter_upwards [hn,hK.eventually_ne hK0] with t ht hk
      exact angular_probe_formula _ _ _ _ _ _ _ _ ht hk
    have hAl : (fun t=>originalAngularProbe gamma (V.spin e t) (V.frames e.val.1 t)
      (V.frames e.val.2 t) (V.rays e t) (frontAligned V e t) (backAligned V e t) w) =ᶠ[𝓝 0]
      (fun t=>probeFormula gamma (nativeProbeData V e a b (frontAligned V e) (backAligned V e) t)) := by
      filter_upwards [hn,hKA.eventually_ne hKA0] with t ht hk
      exact angular_probe_formula _ _ _ _ _ _ _ _ ht hk
    exact hAl.deriv_eq.trans ((native_aligned_probe_transfer V gamma e h a b ha hb).symm.trans (hOrig.deriv_eq.symm.trans (mixed w)))

#print axioms native_aligned_probe_transfer
#print axioms native_angular_radical
end
end LQG.Continuum.EPRLNativeMixedTangents
