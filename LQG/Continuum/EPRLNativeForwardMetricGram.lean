
import LQG.Continuum.EPRLNativeMovingClosure
import LQG.Continuum.EPRLNativeGeometricReadoutJet
import LQG.Continuum.EPRLNativeActualIntrinsicChart

namespace LQG.Continuum.EPRLNativeAffineMetricChart
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeMetricDifferential (castPoint)
open LQG.Continuum.EPRLNativeConormalRigidity
open LQG.Continuum.EPRLNativeRestConormal
open LQG.Continuum.EPRLNativeFluxGramReadout
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeMixedGroup
open LQG.Continuum.EPRLNativeSmoothCriticalChart
open LQG.Continuum.EPRLNativeGramDefect (relativeRatio)
open Complex Matrix Filter
open scoped BigOperators Matrix Topology
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- Forward geometric Gram identity on the true affine conormal branch.
It computes physical spin readouts directly from the original
relative-Gram eigencharts and calibrated determinant scale. -/
theorem actual_forward_metric_gram {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf}
    (V:VertexVariation R) (p q:Vec) (dX:Fin 5→Vec)
    (r:Face→ℝ→ℝ)
    (hX:∀ a,V.frames a=movingFrame p q f hf a)
    (hCrit:∀ e:Face,∀ᶠ t in 𝓝 0,V.rays e t≠(0,0) ∧ sizeSq (V.front e t)=1 ∧ sizeSq (V.back e t)=1 ∧
      lorentzRatio (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t)=1 ∧
      (∀ w,tangentGap (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t) w=0) ∧
      relativeRatio (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t)=r e t)
    (hj:∀ e t,V.spin e t=geometricScale f (1/46656) dX t*
      movingWeight p q (node f e.val.1) t*movingWeight p q (node f e.val.2) t*(boostS (r e t)).re)
    (a b d:Tet):
    geomGram (f:=f) (1/46656) dX (fun i=>normalVelocity p q (covector f i)) a b d=ᶠ[𝓝 0]coherentGram V a b d := by
  filter_upwards [Filter.eventually_all.mpr (fun a:Tet=>native_moving_weighted_gram p q f hf a),
      Filter.eventually_all.mpr hCrit] with t hW hC
  let X:=fun a:Tet=>movingFrame p q f hf a t
  let W:=fun a:Tet=>movingWeight p q (node f a) t
  let N:=fun a:Tet=>movingCov p q (castPoint (node f a)) t
  let s:=geometricScale f (1/46656) dX t
  have hN (a:Tet):covMatrix (N a)=W a • boostGram (X a):=(hW a).symm
  have hAFF (i:Tet):
      affineNormal f (fun i=>normalVelocity p q (covector f i)) i t=N i:=rfl
  have hFlux (a b:Tet) (k:Fin 3):
      coherentFlux V a b k t=s*W a*restAxis (X a) k (covMatrix (N b)) := by
    rw [hN,map_smul,smul_eq_mul]
    rcases lt_trichotomy a b with hab|hab|hba
    · let e:Face:=⟨(a,b),hab⟩
      obtain ⟨hz,hu,hv,hs,hg,hr⟩:=hC e
      have hC' : boostC (r e t)=((boostC (r e t)).re:ℂ):=by
        unfold boostC;apply Complex.ext <;> simp
      have hS' : boostS (r e t)=((boostS (r e t)).re:ℂ):=by
        unfold boostS;apply Complex.ext <;> simp
      rw [hX e.val.1,hX e.val.2] at hs hg hr
      have hh:=rest_face_components (X a) (X b) hz hu hv hs hg _ hr _ _ hC' hS' k
      change (if h:a<b then V.spin ⟨(a,b),h⟩ t*boundaryAxis k (V.front ⟨(a,b),h⟩ t) else _)=_
      rw [dif_pos hab,show (⟨(a,b),hab⟩:Face)=e from rfl,hj e,hh.1]
      change s*W a*W b*(boostS (r e t)).re*boundaryAxis k (V.front e t)=_
      ring
    · subst b
      simp [coherentFlux,rest_self]
    · let e:Face:=⟨(b,a),hba⟩
      obtain ⟨hz,hu,hv,hs,hg,hr⟩:=hC e
      have hC' : boostC (r e t)=((boostC (r e t)).re:ℂ):=by
        unfold boostC;apply Complex.ext <;> simp
      have hS' : boostS (r e t)=((boostS (r e t)).re:ℂ):=by
        unfold boostS;apply Complex.ext <;> simp
      rw [hX e.val.1,hX e.val.2] at hs hg hr
      have hh:=rest_face_components (X b) (X a) hz hu hv hs hg _ hr _ _ hC' hS' k
      unfold coherentFlux
      rw [dif_neg (not_lt_of_gt hba),dif_pos hba,show (⟨(b,a),hba⟩:Face)=e from rfl,hj e,hh.2]
      change s*W b*W a*(boostS (r e t)).re*boundaryAxis k (V.back e t)=_
      ring
  unfold geomGram geomForm coherentGram
  simp only [hAFF]
  change bivGram (fun i j=>s*wedgeEntry (N a) (N b) i j)
    (fun i j=>s*wedgeEntry (N a) (N d) i j)=_
  rw [weighted_rest_gram (X a) (N a) (N b) (N d) (W a) s s (hN a)]
  simp_rw [hFlux]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The actual forward readouts have the same physical first jets
as the geometric Gram; positivity gives the actual spin area jet. -/
theorem actual_forward_metric_readouts {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf}
    (V:VertexVariation R) (p q:Vec) (dX:Fin 5→Vec)
    (r:Face→ℝ→ℝ)
    (hX:∀ a,V.frames a=movingFrame p q f hf a)
    (hCrit:∀ e:Face,∀ᶠ t in 𝓝 0,V.rays e t≠(0,0) ∧ sizeSq (V.front e t)=1 ∧ sizeSq (V.back e t)=1 ∧
      lorentzRatio (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t)=1 ∧
      (∀ w,tangentGap (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t) w=0) ∧
      relativeRatio (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t)=r e t)
    (hj:∀ e t,V.spin e t=geometricScale f (1/46656) dX t*
      movingWeight p q (node f e.val.1) t*movingWeight p q (node f e.val.2) t*(boostS (r e t)).re):
    (∀ a b d,SameJet (geomGram (f:=f) (1/46656) dX (fun i=>normalVelocity p q (covector f i)) a b d) (coherentGram V a b d)) ∧
    (∀ a b,a≠b→SameJet (geomArea (f:=f) (1/46656) dX (fun i=>normalVelocity p q (covector f i)) a b) (faceSpin V a b)) := by
  have hGram (a b d:Tet):SameJet (geomGram (f:=f) (1/46656) dX (fun i=>normalVelocity p q (covector f i)) a b d) (coherentGram V a b d):=by
    have he:=actual_forward_metric_gram V p q dX r hX hCrit hj a b d
    have hD (b:Tet) (k:Fin 3):DifferentiableAt ℝ (coherentFlux V a b k) 0:=by
      unfold coherentFlux
      split
      · exact ((V.spinSmooth _).differentiableAt (by norm_num)).mul (((boundary_axis_smooth k).differentiable (by norm_num) _).comp 0 ((V.frontSmooth _).differentiableAt (by norm_num)))
      · split
        · exact ((V.spinSmooth _).differentiableAt (by norm_num)).mul (((boundary_axis_smooth k).differentiable (by norm_num) _).comp 0 ((V.backSmooth _).differentiableAt (by norm_num)))
        · exact differentiableAt_const _
    have hC:DifferentiableAt ℝ (coherentGram V a b d) 0:=
      (HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>((hD b k).hasDerivAt).fun_mul ((hD d k).hasDerivAt))).differentiableAt
    exact same_jet_of_deriv he.self_of_nhds (hC.hasDerivAt.congr_of_eventuallyEq he) hC.hasDerivAt
  refine ⟨hGram,?_⟩
  intro a b h
  have he:coherentGram V a b b=ᶠ[𝓝 0](fun t=>faceSpin V a b t^2) := by
    filter_upwards [coherentAxis_unit V a b h] with t ht
    rw [coherentGram_shape,ht,mul_one,pow_two]
  have hSq:=(hGram a b b).congr_right he
  have hPos:=faceSpin_positive V a b h
  have hS:=hSq.sqrt (sq_pos_of_pos hPos)
  apply hS.congr_right
  filter_upwards [(faceSpin_diff V a b).continuousAt.eventually (lt_mem_nhds hPos)] with t ht
  exact Real.sqrt_sq ht.le

#print axioms actual_forward_metric_gram
#print axioms actual_forward_metric_readouts
end
end LQG.Continuum.EPRLNativeAffineMetricChart
