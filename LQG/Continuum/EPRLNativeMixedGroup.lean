import LQG.Continuum.EPRLNativeMixedTangents

namespace LQG.Continuum.EPRLNativeMixedGroup
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLOriginalRealLoss
open LQG.Continuum.EPRLNativeMixedTangents
open LQG.Continuum.EPRLOriginalGroupLinearization
open LQG.Continuum.EPRLOriginalMixedProbe
open Complex Filter Matrix
open scoped Topology BigOperators ComplexConjugate Matrix

variable {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf} (V:VertexVariation R)

def nativeFrameCurve (t:ℝ) (i:Tet):Frame:=V.frames i t
def nativeNodeGen (a:Tet) (k:Fin 3) (i:Tet) (t:ℝ):Mat2:=nodeProbe (nativeFrameCurve V t) a k i

theorem native_node_trace (a:Tet) (k:Fin 3) (i:Tet) (t:ℝ):
    (nativeNodeGen V a k i t).trace=0 := by
  unfold nativeNodeGen nodeProbe
  split
  · exact body_rotation_trace _ _
  · simp

theorem native_node_velocity (a:Tet) (k:Fin 3) (i:Tet) (t:ℝ) (z:Spinor):
    endVelocity (V.frames i t) (nativeNodeGen V a k i t) z 0 =
    if i=a then act (I • LightlikePort.pauli k) (transport (V.frames i t) z) else 0 := by
  let X:=V.frames i t
  have hZ:transport (V.frames i t) (0:Spinor)=0:=by apply Prod.ext <;> simp [transport]
  unfold nativeNodeGen nodeProbe
  split <;> rename_i h
  · simp only [if_pos h,endVelocity,hZ,add_zero,nativeFrameCurve]
    unfold bodyRotation nodeLie
    rw [show conjugate (adjFrame X) (conjugate (adjFrame X)⁻¹ (I • LightlikePort.pauli k))=
      (I • LightlikePort.pauli k) by simpa using undo_conjugate (adjFrame X)⁻¹ (I • LightlikePort.pauli k)]
  · simp only [if_neg h,endVelocity,hZ,add_zero]
    apply Prod.ext <;> simp [nodeLie,conjugate,act]

theorem native_node_velocity_smooth (a:Tet) (k:Fin 3) (i:Tet) (e:Face) :
    ContDiffAt ℝ 2 (fun t=>endVelocity (V.frames i t) (nativeNodeGen V a k i t) (V.rays e t) 0) 0 := by
  simp_rw [native_node_velocity V]
  by_cases h:i=a
  · simp only [if_pos h]
    have H:=transported_smooth (V.frameSmooth i) (V.raySmooth e)
    unfold act
    exact ((contDiffAt_const.mul H.fst).add (contDiffAt_const.mul H.snd)).prodMk
      ((contDiffAt_const.mul H.fst).add (contDiffAt_const.mul H.snd))
  · simpa [h] using (contDiffAt_const (c:=(0:Spinor)) (𝕜:=ℝ) (n:=2) (x:=(0:ℝ)))

/-- Common native physical spin/group/ray probe data and its aligned
endpoint replacement both have actual differentiable first jets. -/
theorem native_probe_data_differentiable (e:Face) (a b x y:ℝ→Spinor)
    (ha:DifferentiableAt ℝ a 0) (hb:DifferentiableAt ℝ b 0)
    (hx:DifferentiableAt ℝ x 0) (hy:DifferentiableAt ℝ y 0):
    DifferentiableAt ℝ (nativeProbeData V e a b x y) 0 := by
  have hA:=((transported_smooth (V.frameSmooth e.val.1) (V.raySmooth e)).differentiableAt (by norm_num))
  have hB:=((transported_smooth (V.frameSmooth e.val.2) (V.raySmooth e)).differentiableAt (by norm_num))
  have hJ:=((V.spinSmooth e).differentiableAt (by norm_num))
  exact hJ.prodMk (((hA.prodMk hB).prodMk (hx.prodMk hy)).prodMk
    ((ha.prodMk hb).prodMk (differentiableAt_const _)))

def nativeWedgeNodeProbe (gamma:ℝ) (a:Tet) (k:Fin 3) (e:Face)
    (x y:ℝ→Spinor) (t:ℝ):ℝ :=
  originalGroupProbe gamma (V.spin e t) (V.frames e.val.1 t) (V.frames e.val.2 t)
    (nativeNodeGen V a k e.val.1 t) (nativeNodeGen V a k e.val.2 t) (V.rays e t) (x t) (y t)

theorem native_wedge_node_formula (gamma:ℝ) (a:Tet) (k:Fin 3) (e:Face)
    {x y:ℝ→Spinor} (hx:x 0=V.front e 0) (hy:y 0=V.back e 0)
    (hX:DifferentiableAt ℝ x 0) (hY:DifferentiableAt ℝ y 0):
    let vA:=fun t=>endVelocity (V.frames e.val.1 t) (nativeNodeGen V a k e.val.1 t) (V.rays e t) 0
    let vB:=fun t=>endVelocity (V.frames e.val.2 t) (nativeNodeGen V a k e.val.2 t) (V.rays e t) 0
    nativeWedgeNodeProbe V gamma a k e x y =ᶠ[𝓝 0] (fun t=>probeFormula gamma (nativeProbeData V e vA vB x y t)) := by
  dsimp only
  let K:=fun t=>actualKernel gamma ((V.endA e t,V.endB e t),(x t,y t))
  have hEnds:ContinuousAt (fun t=>((V.endA e t,V.endB e t),(x t,y t))) 0 :=
    (((transported_smooth (V.frameSmooth e.val.1) (V.raySmooth e)).continuousAt.prodMk
      (transported_smooth (V.frameSmooth e.val.2) (V.raySmooth e)).continuousAt).prodMk
      (hX.continuousAt.prodMk hY.continuousAt))
  have hK:ContinuousAt K 0:=(actualKernel_smooth gamma _ (V.wedge_data e).1 (V.wedge_data e).2.1).continuousAt.comp hEnds
  have hK0:K 0≠0:=by simpa [K,hx,hy] using native_probe_nonzero V gamma e
  filter_upwards [hK.eventually_ne hK0,(V.raySmooth e).continuousAt.eventually_ne (V.ray_nonzero e)] with t hk hn
  exact group_probe_formula _ _ _ _ _ _ (native_node_trace V a k _ t) (native_node_trace V a k _ t) _ _ _ hn hk

theorem native_wedge_node_differentiable (gamma:ℝ) (a:Tet) (k:Fin 3) (e:Face)
    {x y:ℝ→Spinor} (hx:x 0=V.front e 0) (hy:y 0=V.back e 0)
    (hX:DifferentiableAt ℝ x 0) (hY:DifferentiableAt ℝ y 0):
    DifferentiableAt ℝ (nativeWedgeNodeProbe V gamma a k e x y) 0 := by
  let vA:=fun t=>endVelocity (V.frames e.val.1 t) (nativeNodeGen V a k e.val.1 t) (V.rays e t) 0
  let vB:=fun t=>endVelocity (V.frames e.val.2 t) (nativeNodeGen V a k e.val.2 t) (V.rays e t) 0
  let D:=nativeProbeData V e vA vB x y
  have hD := native_probe_data_differentiable V e vA vB x y
    ((native_node_velocity_smooth V a k e.val.1 e).differentiableAt (by norm_num))
    ((native_node_velocity_smooth V a k e.val.2 e).differentiableAt (by norm_num)) hX hY
  have hK:actualKernel gamma (D 0).2.1≠0 := by simpa [D,nativeProbeData,hx,hy] using native_probe_nonzero V gamma e
  have hP:=probeFormula_differentiable gamma (D 0) (V.wedge_data e).1 (V.wedge_data e).2.1 hK
  exact (hP.comp 0 hD).congr_of_eventuallyEq (native_wedge_node_formula V gamma a k e hx hy hX hY)

theorem native_wedge_node_transfer (gamma:ℝ) (a:Tet) (k:Fin 3) (e:Face) (h:V.alignTangent e):
    deriv (nativeWedgeNodeProbe V gamma a k e (V.front e) (V.back e)) 0 =
    deriv (nativeWedgeNodeProbe V gamma a k e (frontAligned V e) (backAligned V e)) 0 := by
  let vA:=fun t=>endVelocity (V.frames e.val.1 t) (nativeNodeGen V a k e.val.1 t) (V.rays e t) 0
  let vB:=fun t=>endVelocity (V.frames e.val.2 t) (nativeNodeGen V a k e.val.2 t) (V.rays e t) 0
  have hOrig:=native_wedge_node_formula V gamma a k e rfl rfl
    ((V.frontSmooth e).differentiableAt (by norm_num)) ((V.backSmooth e).differentiableAt (by norm_num))
  have hAlign:=native_wedge_node_formula V gamma a k e (front_alignment V e h).1 (back_alignment V e h).1
    (front_alignment V e h).2.1.differentiableAt (back_alignment V e h).2.1.differentiableAt
  exact hOrig.deriv_eq.trans ((native_aligned_probe_transfer V gamma e h vA vB
    ((native_node_velocity_smooth V a k e.val.1 e).differentiableAt (by norm_num))
    ((native_node_velocity_smooth V a k e.val.2 e).differentiableAt (by norm_num))).trans hAlign.deriv_eq.symm)

theorem native_node_group_radical_at (gamma:ℝ) (loss:iteratedDeriv 2 (V.vertexReal gamma) 0=0)
    (a:Tet) (k:Fin 3)
    (mixed:deriv (fun t=>nodeProbeValue gamma (nativeFrameCurve V t)
      (fun e=>V.spin e t) (fun e=>V.rays e t) (fun e=>V.front e t) (fun e=>V.back e t) a k) 0=0):
    deriv (fun t=>nodeCharge (fun e=>V.spin e t) (fun e=>frontAligned V e t) (fun e=>backAligned V e t) a k) 0=0 := by
  have h:∀ e,V.alignTangent e := (V.original_full_vertex_loss gamma).2.mp loss
  let F:=fun e=>nativeWedgeNodeProbe V gamma a k e (V.front e) (V.back e)
  let A:=fun e=>nativeWedgeNodeProbe V gamma a k e (frontAligned V e) (backAligned V e)
  have hF:∀ e,DifferentiableAt ℝ (F e) 0 := fun e=>native_wedge_node_differentiable V gamma a k e rfl rfl
    ((V.frontSmooth e).differentiableAt (by norm_num)) ((V.backSmooth e).differentiableAt (by norm_num))
  have hA:∀ e,DifferentiableAt ℝ (A e) 0 := fun e=>native_wedge_node_differentiable V gamma a k e
    (front_alignment V e (h e)).1 (back_alignment V e (h e)).1
    (front_alignment V e (h e)).2.1.differentiableAt (back_alignment V e (h e)).2.1.differentiableAt
  have h1:deriv (fun t=>∑ e:Face,F e t) 0 = ∑ e:Face,deriv (F e) 0 :=
    (HasDerivAt.fun_sum (u:=Finset.univ) (fun e _=>(hF e).hasDerivAt)).deriv
  have h2:deriv (fun t=>∑ e:Face,A e t) 0 = ∑ e:Face,deriv (A e) 0 :=
    (HasDerivAt.fun_sum (u:=Finset.univ) (fun e _=>(hA e).hasDerivAt)).deriv
  have hs: ∑ e:Face,deriv (F e) 0 = ∑ e:Face,deriv (A e) 0 :=
    Finset.sum_congr rfl (fun e _=>native_wedge_node_transfer V gamma a k e (h e))
  have hm:deriv (fun t=>∑ e:Face,F e t) 0=0:=mixed
  have hMa:deriv (fun t=>∑ e:Face,A e t) 0=0 :=
    h2.trans (hs.symm.trans (h1.symm.trans hm))
  have hz:∀ᶠ t in 𝓝 0,∀ e,V.rays e t≠(0,0) :=
    Filter.eventually_all.mpr (fun e=>(V.raySmooth e).continuousAt.eventually_ne (V.ray_nonzero e))
  have hu:∀ᶠ t in 𝓝 0,∀ e,sizeSq (frontAligned V e t)=1 :=
    Filter.eventually_all.mpr (fun e=>(front_alignment V e (h e)).2.2.mono (fun t ht=>ht.1))
  have hy:∀ᶠ t in 𝓝 0,∀ e,sizeSq (backAligned V e t)=1 :=
    Filter.eventually_all.mpr (fun e=>(back_alignment V e (h e)).2.2.mono (fun t ht=>ht.1))
  have hSat:∀ᶠ t in 𝓝 0,∀ e,lorentzRatio (V.frames e.val.1 t) (V.frames e.val.2 t)
      (V.rays e t) (frontAligned V e t) (backAligned V e t)=1 :=
    Filter.eventually_all.mpr (fun e=>aligned_ratio V e (h e))
  have heq : (fun t=>∑ e:Face,A e t)=ᶠ[𝓝 0]
      (fun t=>(-2)*nodeCharge (fun e=>V.spin e t) (fun e=>frontAligned V e t) (fun e=>backAligned V e t) a k) := by
    filter_upwards [hz,hu,hy,hSat] with t hZ hU hY hS
    exact original_node_probe_value gamma (nativeFrameCurve V t) _ _ _ _ hZ hU hY hS a k
  rw [heq.deriv_eq,deriv_const_mul_field] at hMa
  linarith

theorem native_node_group_radical (gamma:ℝ) (loss:iteratedDeriv 2 (V.vertexReal gamma) 0=0)
    (mixed:∀ a k,deriv (fun t=>nodeProbeValue gamma (nativeFrameCurve V t)
      (fun e=>V.spin e t) (fun e=>V.rays e t) (fun e=>V.front e t) (fun e=>V.back e t) a k) 0=0):
    ∀ a k,deriv (fun t=>nodeCharge (fun e=>V.spin e t) (fun e=>frontAligned V e t) (fun e=>backAligned V e t) a k) 0=0 := by
  intro a k
  exact native_node_group_radical_at V gamma loss a k (mixed a k)

theorem boundary_axis_smooth (k:Fin 3):ContDiff ℝ 1 (boundaryAxis k) := by
  have hS:ContDiff ℝ 1 (axisSpin k) := by
    unfold axisSpin act
    fun_prop
  have hH:ContDiff ℝ 1 (fun z:Spinor=>herm z (axisSpin k z)) := by
    unfold herm
    exact ((Complex.conjCLE.contDiff.comp contDiff_fst).mul hS.fst).add
      ((Complex.conjCLE.contDiff.comp contDiff_snd).mul hS.snd)
  exact Complex.reCLM.contDiff.comp hH

/-- Closure of the original unretracted normal variations, not merely
some aligned replacement. The two physical closure derivatives coincide
because all physical endpoint first jets have been preserved. -/
theorem native_original_node_charge_radical_at (gamma:ℝ) (loss:iteratedDeriv 2 (V.vertexReal gamma) 0=0)
    (a:Tet) (k:Fin 3)
    (mixed:deriv (fun t=>nodeProbeValue gamma (nativeFrameCurve V t)
      (fun e=>V.spin e t) (fun e=>V.rays e t) (fun e=>V.front e t) (fun e=>V.back e t) a k) 0=0):
    deriv (fun t=>nodeCharge (fun e=>V.spin e t) (fun e=>V.front e t) (fun e=>V.back e t) a k) 0=0 := by
  have h:∀ e,V.alignTangent e := (V.original_full_vertex_loss gamma).2.mp loss
  let F:=fun e t=>V.spin e t*(if e.val.1=a then boundaryAxis k (V.front e t)
    else if e.val.2=a then boundaryAxis k (V.back e t) else 0)
  let A:=fun e t=>V.spin e t*(if e.val.1=a then boundaryAxis k (frontAligned V e t)
    else if e.val.2=a then boundaryAxis k (backAligned V e t) else 0)
  have hAx:∀ e,HasDerivAt (fun t=>boundaryAxis k (frontAligned V e t))
      (deriv (fun t=>boundaryAxis k (V.front e t)) 0) 0 := by
    intro e
    have H:HasFDerivAt (boundaryAxis k) (fderiv ℝ (boundaryAxis k) (V.front e 0)) (V.front e 0) :=
      ((boundary_axis_smooth k).differentiable (by norm_num) _).hasFDerivAt
    have h1:=H.comp_hasDerivAt 0 ((V.frontSmooth e).differentiableAt (by norm_num)).hasDerivAt
    have h2:=H.comp_hasDerivAt_of_eq 0 (front_alignment V e (h e)).2.1 (front_alignment V e (h e)).1.symm
    exact h2.congr_deriv h1.deriv.symm
  have hAy:∀ e,HasDerivAt (fun t=>boundaryAxis k (backAligned V e t))
      (deriv (fun t=>boundaryAxis k (V.back e t)) 0) 0 := by
    intro e
    have H:HasFDerivAt (boundaryAxis k) (fderiv ℝ (boundaryAxis k) (V.back e 0)) (V.back e 0) :=
      ((boundary_axis_smooth k).differentiable (by norm_num) _).hasFDerivAt
    have h1:=H.comp_hasDerivAt 0 ((V.backSmooth e).differentiableAt (by norm_num)).hasDerivAt
    have h2:=H.comp_hasDerivAt_of_eq 0 (back_alignment V e (h e)).2.1 (back_alignment V e (h e)).1.symm
    exact h2.congr_deriv h1.deriv.symm
  have hF:∀ e,DifferentiableAt ℝ (F e) 0 := by
    intro e
    unfold F
    have hj: DifferentiableAt ℝ (V.spin e) 0 := (V.spinSmooth e).differentiableAt (by norm_num)
    by_cases h1:e.val.1=a
    · simp only [if_pos h1]
      exact hj.mul (((boundary_axis_smooth k).differentiable (by norm_num) _).comp 0 ((V.frontSmooth e).differentiableAt (by norm_num)))
    · by_cases h2:e.val.2=a
      · simp only [if_neg h1,if_pos h2]
        exact hj.mul (((boundary_axis_smooth k).differentiable (by norm_num) _).comp 0 ((V.backSmooth e).differentiableAt (by norm_num)))
      · simp [h1,h2]
  have hA:∀ e,HasDerivAt (A e) (deriv (F e) 0) 0 := by
    intro e
    have hj:=((V.spinSmooth e).differentiableAt (by norm_num)).hasDerivAt
    by_cases h1:e.val.1=a
    · have h0:boundaryAxis k (frontAligned V e 0)=boundaryAxis k (V.front e 0):=congrArg _ (front_alignment V e (h e)).1
      have hD:=hj.fun_mul (hAx e)
      have hF0:HasDerivAt (fun t=>boundaryAxis k (V.front e t)) (deriv (fun t=>boundaryAxis k (V.front e t)) 0) 0:=
        (((boundary_axis_smooth k).differentiable (by norm_num) _).comp 0 ((V.frontSmooth e).differentiableAt (by norm_num))).hasDerivAt
      have hFder : deriv (F e) 0 = deriv (V.spin e) 0 * boundaryAxis k (V.front e 0) + V.spin e 0 * deriv (fun t=>boundaryAxis k (V.front e t)) 0 := by
        simpa [F,h1] using (hj.fun_mul hF0).deriv
      rw [hFder]
      simpa [A,h1,h0] using hD
    · by_cases h2:e.val.2=a
      · have h0:boundaryAxis k (backAligned V e 0)=boundaryAxis k (V.back e 0):=congrArg _ (back_alignment V e (h e)).1
        have hD:=hj.fun_mul (hAy e)
        have hF0:HasDerivAt (fun t=>boundaryAxis k (V.back e t)) (deriv (fun t=>boundaryAxis k (V.back e t)) 0) 0:=
          (((boundary_axis_smooth k).differentiable (by norm_num) _).comp 0 ((V.backSmooth e).differentiableAt (by norm_num))).hasDerivAt
        have hFder : deriv (F e) 0 = deriv (V.spin e) 0 * boundaryAxis k (V.back e 0) + V.spin e 0 * deriv (fun t=>boundaryAxis k (V.back e t)) 0 := by
          simpa [F,h1,h2] using (hj.fun_mul hF0).deriv
        rw [hFder]
        simpa [A,h1,h2,h0] using hD
      · simpa [A,F,h1,h2] using hasDerivAt_const (0:ℝ) (0:ℝ)
  have dF:deriv (fun t=>∑ e:Face,F e t) 0 = ∑ e:Face,deriv (F e) 0 :=
    (HasDerivAt.fun_sum (u:=Finset.univ) (fun e _=>(hF e).hasDerivAt)).deriv
  have dA:deriv (fun t=>∑ e:Face,A e t) 0 = ∑ e:Face,deriv (F e) 0 :=
    (HasDerivAt.fun_sum (u:=Finset.univ) (fun e _=>hA e)).deriv
  have hm:deriv (fun t=>∑ e:Face,A e t) 0=0:=native_node_group_radical_at V gamma loss a k mixed
  change deriv (fun t=>∑ e:Face,F e t) 0=0
  exact dF.trans (dA.symm.trans hm)

theorem native_original_node_charge_radical (gamma:ℝ) (loss:iteratedDeriv 2 (V.vertexReal gamma) 0=0)
    (mixed:∀ a k,deriv (fun t=>nodeProbeValue gamma (nativeFrameCurve V t)
      (fun e=>V.spin e t) (fun e=>V.rays e t) (fun e=>V.front e t) (fun e=>V.back e t) a k) 0=0):
    ∀ a k,deriv (fun t=>nodeCharge (fun e=>V.spin e t) (fun e=>V.front e t) (fun e=>V.back e t) a k) 0=0 := by
  intro a k
  exact native_original_node_charge_radical_at V gamma loss a k (mixed a k)

#print axioms native_original_node_charge_radical

#print axioms native_wedge_node_transfer
#print axioms native_node_group_radical
end
end LQG.Continuum.EPRLNativeMixedGroup
