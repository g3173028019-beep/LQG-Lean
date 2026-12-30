import LQG.Continuum.EPRLNativeFullChartVariation
import LQG.Continuum.EPRLNativeGroupRetraction
import LQG.Continuum.EPRLNativeCP1RayRetraction
import LQG.Continuum.EPRLNativeSmoothCriticalChart

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLOriginalRealLoss
open LQG.Continuum.EPRLNativeEigenprojector
open Complex Filter Matrix
open scoped Topology Matrix ComplexConjugate
set_option maxHeartbeats 350000

theorem coordinateRaw_zero : coordinateRaw (0:Triple)=(1:Mat2) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [coordinateRaw,raw,readTriple,h,hi,Matrix.one_apply]

/-- Actual chart inverse uses the physical determinant-one
relative matrix of the moving node, with the original reference frame. -/
def relativeRaw (S:CriticalConfiguration) (i:Tet) (X:Frame):Mat2 :=
  (X*(S.D.frame i)⁻¹).valᴴ

theorem relativeRaw_det (S:CriticalConfiguration) (i:Tet) (X:Frame):
    (relativeRaw S i X).det=1 := by
  have h:(X*(S.D.frame i)⁻¹).val.det=1:=(X*(S.D.frame i)⁻¹).property
  rw [relativeRaw,Matrix.det_conjTranspose,h]
  simp

theorem relativeRaw_base (S:CriticalConfiguration) (i:Tet):
    relativeRaw S i (S.D.frame i)=1 := by
  simp [relativeRaw]

def readMovingFrame (S:CriticalConfiguration) (i:Tet) (X:Frame):Triple :=
  retractRaw 0 (relativeRaw S i X)

theorem readMovingFrame_base (S:CriticalConfiguration) (i:Tet):
    readMovingFrame S i (S.D.frame i)=0 := by
  rw [readMovingFrame,relativeRaw_base,←coordinateRaw_zero,retractRaw_base]

theorem readMovingFrame_recovers (S:CriticalConfiguration) (i:Tet) (X:Frame)
    (hn:(relativeRaw S i X) 1 1≠0):
    (frame 1 one_ne_zero (readTriple (readMovingFrame S i X)) 1)*S.D.frame i=X := by
  have hRaw:=retractRaw_recovers 0 (relativeRaw S i X) (relativeRaw_det S i X) hn
  change raw 1 (readTriple (readMovingFrame S i X)) 1=(X*(S.D.frame i)⁻¹).valᴴ at hRaw
  have hFrame:frame 1 one_ne_zero (readTriple (readMovingFrame S i X)) 1=X*(S.D.frame i)⁻¹ := by
    apply Subtype.ext
    change (raw 1 (readTriple (readMovingFrame S i X)) 1)ᴴ=(X*(S.D.frame i)⁻¹).val
    rw [hRaw,Matrix.conjTranspose_conjTranspose]
  rw [hFrame, mul_assoc,inv_mul_cancel,mul_one]

theorem relativeRaw_smooth (S:CriticalConfiguration) (i:Tet) {X:ℝ→Frame}
    (hX:∀ a b,ContDiffAt ℝ 2 (fun t=>(X t).val a b) 0) (a b:Fin 2):
    ContDiffAt ℝ 2 (fun t=>relativeRaw S i (X t) a b) 0 := by
  have H:ContDiffAt ℝ 2 (fun t=>((X t).val*((S.D.frame i)⁻¹).val) b a) 0 := by
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    exact ((hX b 0).mul contDiffAt_const).add ((hX b 1).mul contDiffAt_const)
  exact Complex.conjCLE.contDiff.contDiffAt.comp 0 H

theorem readMovingFrame_smooth (S:CriticalConfiguration) (i:Tet) {X:ℝ→Frame}
    (h0:X 0=S.D.frame i)
    (hX:∀ a b,ContDiffAt ℝ 2 (fun t=>(X t).val a b) 0):
    ContDiffAt ℝ 2 (fun t=>readMovingFrame S i (X t)) 0 := by
  let K:=fun t=>relativeRaw S i (X t)
  have hK0:K 0=1:=by rw [show K 0=relativeRaw S i (X 0) from rfl,h0,relativeRaw_base]
  have hb:K 0 1 1=1:=by rw [hK0];rfl
  have hN:K 0 1 1≠0:=hb.trans_ne one_ne_zero
  have hD:ContDiffAt ℝ 2 (fun t=>K t 1 1) 0:=relativeRaw_smooth S i hX 1 1
  have hq:ContDiffAt ℝ 2 (fun t=>K t 1 1/(coordinateRaw 0) 1 1) 0:=by
    simp only [div_eq_mul_inv]
    exact hD.mul contDiffAt_const
  have hs:(fun t=>K t 1 1/(coordinateRaw 0) 1 1) 0∈slitPlane:=by simp [hb,coordinateRaw_zero]
  have hl:=((Complex.contDiffAt_log (n:=2) hs).restrict_scalars ℝ).comp 0 hq
  unfold readMovingFrame retractRaw
  change ContDiffAt ℝ 2 (fun t:ℝ=>((0:ℂ)-Complex.log (K t 1 1/(coordinateRaw 0) 1 1),
    K t 0 1/K t 1 1,K t 1 0/K t 1 1)) 0
  have hKi:ContDiffAt ℝ 2 (fun t=>(K t 1 1)⁻¹) 0 :=hD.inv hN
  simp only [div_eq_mul_inv]
  exact (contDiffAt_const.sub hl).prodMk
    (((relativeRaw_smooth S i hX 0 1).mul hKi).prodMk ((relativeRaw_smooth S i hX 1 0).mul hKi))

def readMovingRay (S:CriticalConfiguration) (e:Face) (z:Spinor):ℂ :=
  (transport (S.atlas e).P z).2/(transport (S.atlas e).P z).1

theorem moving_ray_reference_coordinates (S:CriticalConfiguration) (e:Face):
    transport (S.atlas e).P (S.ray e 0)=(1,0) := by
  rw [native_ray_coordinate,←transport_mul_frame,inv_mul_cancel]
  simp [transport,chart]

theorem readMovingRay_base (S:CriticalConfiguration) (e:Face):
    readMovingRay S e (S.ray e 0)=0:=by
  rw [readMovingRay,moving_ray_reference_coordinates]
  norm_num

theorem readMovingRay_recovers (S:CriticalConfiguration) (e:Face) (z:Spinor)
    (hn:(transport (S.atlas e).P z).1≠0):
    z=scale (transport (S.atlas e).P z).1 (transport (S.atlas e).P⁻¹ (chart (readMovingRay S e z))) := by
  have h:transport (S.atlas e).P z=
    scale (transport (S.atlas e).P z).1 (chart (readMovingRay S e z)) := by
    apply Prod.ext
    · simp [scale,chart]
    · simp [scale,chart,readMovingRay]
      field_simp [hn]
  have H:=congrArg (transport (S.atlas e).P⁻¹) h
  rw [←transport_mul_frame,mul_inv_cancel,transport_scale] at H
  simpa [transport] using H

theorem readMovingRay_smooth (S:CriticalConfiguration) (e:Face) {z:ℝ→Spinor}
    (h0:z 0=S.ray e 0) (hz:ContDiffAt ℝ 2 z 0):
    ContDiffAt ℝ 2 (fun t=>readMovingRay S e (z t)) 0 := by
  have ht:=transported_smooth (X:=fun _=> (S.atlas e).P) (fun _ _=>contDiffAt_const) hz
  have hn:(transport (S.atlas e).P (z 0)).1≠0:=by rw [h0,moving_ray_reference_coordinates];exact one_ne_zero
  unfold readMovingRay
  simp only [div_eq_mul_inv]
  have hI:ContDiffAt ℝ 2 (fun t=>(transport (S.atlas e).P (z t)).1⁻¹) 0:=ht.fst.inv hn
  exact ht.snd.mul hI

def metricLieRead (S:CriticalConfiguration) (X:Tet→ℝ→Frame) (z:Face→ℝ→Spinor) (t:ℝ):LieDomain :=
  (fun i=>readMovingFrame S i.succ (X i.succ t),fun e=>readMovingRay S e (z e t))

/-- The actual group and CP1 coordinates recover any genuine smooth
anchored native metric curve at the original reference. The ray
rescaling is kept explicit (the original homogeneous kernel is
unchanged), so no endpoint variation is assumed independent. -/
theorem metric_internal_readback (S:CriticalConfiguration) (X:Tet→ℝ→Frame) (z:Face→ℝ→Spinor)
    (hX0:∀ i,X i 0=S.D.frame i) (hz0:∀ e,z e 0=S.ray e 0)
    (hX:∀ i a b,ContDiffAt ℝ 2 (fun t=>(X i t).val a b) 0)
    (hz:∀ e,ContDiffAt ℝ 2 (z e) 0)
    (anchor:∀ᶠ t in 𝓝 0,X 0 t=S.D.frame 0):
    metricLieRead S X z 0=0 ∧ ContDiffAt ℝ 2 (metricLieRead S X z) 0 ∧
      ∀ᶠ t in 𝓝 0,
        (∀ i,fullMovingFrame S i (metricLieRead S X z t)=X i t) ∧
        ∀ e,(transport (S.atlas e).P (z e t)).1≠0 ∧
          z e t=scale (transport (S.atlas e).P (z e t)).1 (S.ray e (metricLieRead S X z t)) := by
  refine ⟨?_,?_,?_⟩
  · apply Prod.ext
    · funext i
      change readMovingFrame S i.succ (X i.succ 0)=0
      rw [hX0,readMovingFrame_base]
    · funext e
      change readMovingRay S e (z e 0)=0
      rw [hz0,readMovingRay_base]
  · apply ContDiffAt.prodMk
    · exact contDiffAt_pi.mpr (fun i=>readMovingFrame_smooth S i.succ (hX0 i.succ) (hX i.succ))
    · exact contDiffAt_pi.mpr (fun e=>readMovingRay_smooth S e (hz0 e) (hz e))
  · have hNearX (i:Tet):∀ᶠ t in 𝓝 0,(relativeRaw S i (X i t)) 1 1≠0 :=
      (relativeRaw_smooth S i (hX i) 1 1).continuousAt.eventually_ne
        (by rw [hX0,relativeRaw_base];exact one_ne_zero)
    have hNearZ (e:Face):∀ᶠ t in 𝓝 0,(transport (S.atlas e).P (z e t)).1≠0 :=
      ((transported_smooth (X:=fun _=>(S.atlas e).P) (fun _ _=>contDiffAt_const) (hz e)).fst.continuousAt.eventually_ne
        (by rw [hz0,moving_ray_reference_coordinates];exact one_ne_zero))
    filter_upwards [eventually_all.mpr hNearX,eventually_all.mpr hNearZ,anchor] with t htX htZ ha
    constructor
    · intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · rw [ha]
        have hN:node (metricLieRead S X z t) 0=0:=rfl
        unfold fullMovingFrame
        rw [hN]
        have h:frame 1 one_ne_zero (readTriple (0:Triple)) 1=(1:Frame):=by
          apply Subtype.ext
          change (coordinateRaw (0:Triple))ᴴ=_
          rw [coordinateRaw_zero,Matrix.conjTranspose_one]
          rfl
        rw [h,one_mul]
      · exact readMovingFrame_recovers S j.succ (X j.succ t) (htX j.succ)
    · intro e
      refine ⟨htZ e,?_⟩
      rw [native_ray_coordinate S]
      exact readMovingRay_recovers S e (z e t) (htZ e)

#print axioms readMovingFrame_recovers
#print axioms metric_internal_readback
end
end LQG.Continuum.EPRLNativeFullChart
