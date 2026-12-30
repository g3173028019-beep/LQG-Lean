import LQG.Continuum.EPRLNativeFiveGramChart
import LQG.Continuum.EPRLNativeSixRodInverse

namespace LQG.Continuum.EPRLNativeFiveGramChart
noncomputable section
open EPRLNativeFluxGramReadout
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeConormalRigidity
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeOriginalLinearizedEquations
open LQG.Continuum.EPRLNativeMixedGroup
open LQG.Continuum.EPRLOriginalAngularLinearization
open LQG.Continuum.EPRLOriginalGroupLinearization
open LQG.Continuum.EPRLNativeClosureTransport (charge charge_zero)
open Matrix
open scoped BigOperators Matrix Topology
set_option maxHeartbeats 350000

def triple (n:Fin 4→V3) (i:Fin 4):ℝ:=d ((n 0) ⨯₃ (n 1)) (n i)

theorem weighted_ref_det (n:Fin 4→V3) (w:Fin 4→ℝ):
    measuredDet (fun i j=>w i*w j*d (n i) (n j))=
      (w 0*w 1*w 2)^2*(triple n 2)^2 := by
  simp [measuredDet,triple,d,cross_apply,Matrix.vecHead,Matrix.vecTail,vec3_dotProduct]
  ring

theorem triple_ends (n:Fin 4→V3):triple n 0=0 ∧ triple n 1=0 := by
  constructor <;> simp [triple,d,cross_apply,Matrix.vecHead,Matrix.vecTail,vec3_dotProduct] <;> ring

/-- The actual full reference Gram determinant and conservation of
the four positive face vectors imply every nonzero denominator in
the literal five-Gram chart. -/
theorem nondegenerate_reference_chart (n:Fin 4→V3) (w:Fin 4→ℝ)
    (hu:∀ i,d (n i) (n i)=1) (hw:∀ i,0<w i)
    (hD:0<measuredDet (fun i j=>w i*w j*d (n i) (n j)))
    (hcl:∀ k:Fin 3,∑ i:Fin 4,w i*n i k=0):
    0<1-(fiveGram n 0)^2 ∧ toCoord n (n 2) 2≠0 ∧ toCoord n (n 3) 2≠0 := by
  have hT2:triple n 2≠0 := by
    intro h
    rw [weighted_ref_det,h,zero_pow,mul_zero] at hD <;> norm_num at hD
  have hT3:triple n 3≠0 := by
    have hs:∑ i:Fin 4,w i*triple n i=0:=by
      simp only [triple,d,dotProduct,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k _
      have he:∑ i:Fin 4,w i*((n 0 ⨯₃ n 1) k*n i k)=
        (n 0 ⨯₃ n 1) k*(∑ i:Fin 4,w i*n i k) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl;intro i _;ring
      rw [he,hcl,mul_zero]
    rw [Fin.sum_univ_four,(triple_ends n).1,(triple_ends n).2,mul_zero,mul_zero,zero_add,zero_add] at hs
    intro h; rw [h,mul_zero,add_zero] at hs
    exact hT2 ((mul_eq_zero.mp hs).resolve_left (hw 2).ne')
  have hDcross:d (n 0 ⨯₃ n 1) (n 0 ⨯₃ n 1)=1-(fiveGram n 0)^2:=by
    have H (u v:V3):d (u ⨯₃ v) (u ⨯₃ v)=d u u*d v v-(d u v)^2:=by
      simp [d,cross_apply,Matrix.vecHead,Matrix.vecTail,vec3_dotProduct];ring
    rw [H,hu 0,hu 1,one_mul]
    rfl
  have hb:0<1-(fiveGram n 0)^2 := by
    rw [←hDcross]
    have hN:0≤d (n 0 ⨯₃ n 1) (n 0 ⨯₃ n 1):=by
      unfold d dotProduct
      exact Finset.sum_nonneg (fun k _=>mul_self_nonneg _)
    apply lt_of_le_of_ne hN
    intro hz
    have hX:n 0 ⨯₃ n 1=0:=dotProduct_self_eq_zero.mp hz.symm
    exact hT2 (by simp [triple,hX,d])
  have hzCoord (i:Fin 4):toCoord n (n i) 2=triple n i/beta (fiveGram n) := by
    rw [toCoord_component]
    change d (e2 n) (n i)=_
    unfold e2 e0 e1 triple
    simp [d,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]
    field_simp [(Real.sqrt_pos.2 hb).ne']
    ring
  exact ⟨hb,by rw [hzCoord];exact div_ne_zero hT2 (Real.sqrt_pos.2 hb).ne',
    by rw [hzCoord];exact div_ne_zero hT3 (Real.sqrt_pos.2 hb).ne'⟩


/-- Literal native reference, as a constant path. The original real
loss and all original mixed equations have zero derivatives here,
so the already-proved native geometric tensor reconstruction applies
without a separate reference metric positivity premise. -/
def refConstant {f:Flag} {hf:f∈nativeFlags} (R:NativeReference f hf):VertexVariation R where
  frames i _:=nativeFrame f hf i
  rays e _:=R.z e
  front e _:=R.xi e
  back e _:=R.eta e
  spin e _:=physicalArea f e.val.1 e.val.2
  frames0 _:=rfl
  rays0 _:=rfl
  front0 _:=rfl
  back0 _:=rfl
  spin0 _:=rfl
  frameSmooth _ _ _:=contDiffAt_const
  raySmooth _:=contDiffAt_const
  frontSmooth _:=contDiffAt_const
  backSmooth _:=contDiffAt_const
  spinSmooth _:=contDiffAt_const
  unitFront e:=Filter.Eventually.of_forall (fun _=>R.unitFront e)
  unitBack e:=Filter.Eventually.of_forall (fun _=>R.unitBack e)

def refNormals {f:Flag} {hf:f∈nativeFlags} (R:NativeReference f hf) (a:Tet):Fin 4→V3 :=
  fun i k=>coherentAxis (refConstant R) a (tetOpp a i) k 0
def refWeights {f:Flag} {hf:f∈nativeFlags} (R:NativeReference f hf) (a:Tet):Fin 4→ℝ :=
  fun i=>faceSpin (refConstant R) a (tetOpp a i) 0

theorem refNormals_unit {f:Flag} {hf:f∈nativeFlags} (R:NativeReference f hf) (a:Tet) (i:Fin 4):
    d (refNormals R a i) (refNormals R a i)=1 :=
  (coherentAxis_unit (refConstant R) a (tetOpp a i) (tetOpp_ne a i)).self_of_nhds

theorem refWeights_pos {f:Flag} {hf:f∈nativeFlags} (R:NativeReference f hf) (a:Tet) (i:Fin 4):
    0<refWeights R a i:=faceSpin_positive (refConstant R) a (tetOpp a i) (tetOpp_ne a i)

theorem refFlux_closed {f:Flag} {hf:f∈nativeFlags} (R:NativeReference f hf) (a:Tet) (k:Fin 3):
    ∑ i:Fin 4,refWeights R a i*refNormals R a i k=0 := by
  let V:=refConstant R
  let F:=fun b:Tet=>coherentFlux V a b k 0
  have h0:F a=0:=by simp [F,coherentFlux]
  have h1:∑ b:Tet,F b=charge V a k 0:=by
    rw [←nodeSumNeighbors a F h0]
    unfold charge nodeCharge
    apply Finset.sum_congr rfl
    intro e _
    by_cases h:e.val.1=a
    · subst a;simp [F,coherentFlux,e.property]
    · by_cases h':e.val.2=a
      · subst a;simp [F,coherentFlux,not_lt_of_gt e.property,e.property,e.property.ne]
      · simp [h,h']
  have h2:∑ i:Fin 4,F (tetOpp a i)=∑ b:Tet,F b:=by
    rw [Fin.sum_univ_succAbove _ a,h0,zero_add]
    simp [tetOpp,tetVertex,oppIndex,Fin.sum_univ_four];ring
  calc
    _ = ∑ i:Fin 4,F (tetOpp a i) := by
      unfold refWeights refNormals F V
      simp_rw [coherentFlux_axis]
    _ = 0 := by rw [h2,h1,charge_zero]

theorem actual_ref_gram_pos {f:Flag} {hf:f∈nativeFlags} (R:NativeReference f hf) (a:Tet):
    0<measuredDet (fun i j=>refWeights R a i*refWeights R a j*d (refNormals R a i) (refNormals R a j)) := by
  let V:=refConstant R
  have hL:iteratedDeriv 2 (V.vertexReal 1) 0=0:=by
    rw [show V.vertexReal 1=(fun _:ℝ=>V.vertexReal 1 0) from rfl]
    rw [iteratedDeriv_const];norm_num
  have hA:∀ e:Face,∀ w,deriv (fun t=>originalAngularProbe 1 (V.spin e t) (V.frames e.val.1 t)
      (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t) w) 0=0:=by
    intro e w
    have he:(fun t=>originalAngularProbe 1 (V.spin e t) (V.frames e.val.1 t) (V.frames e.val.2 t)
      (V.rays e t) (V.front e t) (V.back e t) w)=
        fun _:ℝ=>originalAngularProbe 1 (V.spin e 0) (V.frames e.val.1 0) (V.frames e.val.2 0)
          (V.rays e 0) (V.front e 0) (V.back e 0) w := by funext t;rfl
    rw [he];exact deriv_const _ _
  have hB:∀ a:Tet,a≠0→∀ k:Fin 3,deriv (fun t=>nodeProbeValue 1 (nativeFrameCurve V t)
      (fun e=>V.spin e t) (fun e=>V.rays e t) (fun e=>V.front e t) (fun e=>V.back e t) a k) 0=0 := by
    intro a _ k
    have he:(fun t=>nodeProbeValue 1 (nativeFrameCurve V t) (fun e=>V.spin e t)
      (fun e=>V.rays e t) (fun e=>V.front e t) (fun e=>V.back e t) a k)=
        fun _:ℝ=>nodeProbeValue 1 (nativeFrameCurve V 0) (fun e=>V.spin e 0)
          (fun e=>V.rays e 0) (fun e=>V.front e 0) (fun e=>V.back e 0) a k := by funext t;rfl
    rw [he];exact deriv_const _ _
  obtain ⟨c,hc,dX,D,hInv,hGram,hArea,_⟩:=actual_original_geometric_readouts V 1 0 hL hA hB
  have hCal:=actual_common_calibration V c dX D hInv hArea
  obtain ⟨s,hs,hG⟩:=actual_tet_metric_gram_jet f hf c dX D hInv hCal a
  have hJ (i j:Fin 4):SameJet (fun t=>coherentGram V a (tetOpp a i) (tetOpp a j) t)
      (fun t=>tetMixedGram f dX a s t i j) :=
    (hGram a (tetOpp a i) (tetOpp a j)).symm.trans (hG i j)
  have hRef:(fun i j=>refWeights R a i*refWeights R a j*d (refNormals R a i) (refNormals R a j))=
      tetMixedGram f dX a s 0 := by
    funext i j
    calc
      _ = coherentGram V a (tetOpp a i) (tetOpp a j) 0 := by rw [coherentGram_shape];rfl
      _ = _ := (hJ i j).1
  have hDpos:=native_tet_metric_pos f hf dX a
  have he:measuredDet (tetMixedGram f dX a s 0)=(metricDetCurve f dX a 0)^2/64 := by
    unfold tetMixedGram metricDetCurve
    rw [signed_det _ _ _ _ _ _ _ hs,area_gram_det]
  rw [hRef,he];positivity

theorem actual_native_reference_nondegenerate {f:Flag} {hf:f∈nativeFlags}
    (R:NativeReference f hf) (a:Tet):
    0<1-(fiveGram (refNormals R a) 0)^2 ∧
      toCoord (refNormals R a) (refNormals R a 2) 2≠0 ∧
      toCoord (refNormals R a) (refNormals R a 3) 2≠0 :=
  nondegenerate_reference_chart _ _ (refNormals_unit R a) (refWeights_pos R a)
    (actual_ref_gram_pos R a) (refFlux_closed R a)

/-- Transfer from the exact native critical datum of the original
continuous-area vertex to the physical reference shape chart. -/
def referenceOfCritical {f:Flag} {hf:f∈nativeFlags} (S:CriticalConfiguration)
    (hframe:S.D.frame=nativeFrame f hf)
    (hclose:∀ a k,(∑ e:Face,if e.val.1=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.front e)
      else if e.val.2=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.back e) else 0)=0):
    NativeReference f hf where
  z:=S.D.z
  xi:=S.D.front
  eta:=S.D.back
  nonzero:=S.D.nonzero
  unitFront:=S.D.unitFront
  unitBack:=S.D.unitBack
  saturates e:=by rw [←hframe];exact S.saturates e
  angular e v:=by rw [←hframe];exact S.angular e v
  closure:=hclose

theorem actual_critical_normals_nondegenerate {f:Flag} {hf:f∈nativeFlags}
    (S:CriticalConfiguration) (hframe:S.D.frame=nativeFrame f hf)
    (hclose:∀ a k,(∑ e:Face,if e.val.1=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.front e)
      else if e.val.2=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.back e) else 0)=0)
    (a:Tet):
    let n:Fin 4→V3:=fun i k=>boundaryAxis k (if (tetFace a i).val.1=a
      then S.D.front (tetFace a i) else S.D.back (tetFace a i))
    0<1-(fiveGram n 0)^2 ∧ toCoord n (n 2) 2≠0 ∧ toCoord n (n 3) 2≠0 := by
  let R:=referenceOfCritical S hframe hclose
  let n:Fin 4→V3:=fun i k=>boundaryAxis k (if (tetFace a i).val.1=a
    then S.D.front (tetFace a i) else S.D.back (tetFace a i))
  have hN:refNormals R a=n:=by
    funext i k
    unfold refNormals coherentAxis n
    by_cases h:a<tetOpp a i
    · simp [tetFace,h,refConstant,R,referenceOfCritical]
    · have h':tetOpp a i<a:=(lt_or_gt_of_ne (tetOpp_ne a i)).resolve_left h
      simp [tetFace,h,h',h'.ne,refConstant,R,referenceOfCritical]
  have H:=actual_native_reference_nondegenerate R a
  rw [hN] at H
  exact H

#print axioms nondegenerate_reference_chart
#print axioms actual_native_reference_nondegenerate
#print axioms actual_critical_normals_nondegenerate
end
end LQG.Continuum.EPRLNativeFiveGramChart
