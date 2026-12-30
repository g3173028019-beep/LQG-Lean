import LQG.Continuum.EPRLNativeGramCoefficient
import LQG.Continuum.EPRLNativeWeightedRows
import LQG.Continuum.EPRLNativeRapidityGram

/-! The final native actual single signed sinh readout on both ends of
every original physical wedge, obtained from original alignment and
mixed CP1 stationarity. This instantiates the earlier reconstruction
FaceSinhJet interface rather than assuming its scalar and mixed rows. -/
namespace LQG.Continuum.EPRLNativeFaceSinhJet
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeGramDerivative
open LQG.Continuum.EPRLNativeGramCoefficient
open LQG.Continuum.EPRLNativeWeightedRows
open LQG.Continuum.EPRLOriginalAngularLinearization
open Complex Filter Matrix
open scoped Matrix Topology ComplexConjugate
set_option maxHeartbeats 300000

def realC (r:ℝ):ℝ := (r+r⁻¹)/2
def realS (r:ℝ):ℝ := (r-r⁻¹)/2
lemma boostC_real (r:ℝ) : boostC r=(realC r:ℂ) := by unfold boostC realC; push_cast;rfl
lemma boostS_real (r:ℝ) : boostS r=(realS r:ℂ) := by unfold boostS realS; push_cast;rfl

/-- The actual linear Pauli rest readout preserves the entire
zero first jet entrywise, with no extra readout assumption. -/
theorem zero_jet_normal_read (k:Fin 3) (M:ℝ→Mat2)
    (h:∀ a b,ZeroJet (fun t=>M t a b)) :
    normalRead k (M 0)=0 ∧ HasDerivAt (fun t=>normalRead k (M t)) 0 0 := by
  let P:=LightlikePort.pauli k
  have h00:=ZeroJet.left_mul (differentiableAt_const (P 0 0)) (h 0 0)
  have h01:=ZeroJet.left_mul (differentiableAt_const (P 0 1)) (h 1 0)
  have h10:=ZeroJet.left_mul (differentiableAt_const (P 1 0)) (h 0 1)
  have h11:=ZeroJet.left_mul (differentiableAt_const (P 1 1)) (h 1 1)
  have hs : ZeroJet (fun t=>(P*M t).trace) := by
    apply ((h00.add h01).add (h10.add h11)).congr
    filter_upwards with t
    simp [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  have hdiv : ZeroJet (fun t=>(P*M t).trace/2) := by
    apply (hs.right_mul (differentiableAt_const ((2:ℂ)⁻¹))).congr
    filter_upwards with t
    ring
  refine ⟨?_,?_⟩
  · change ((P*M 0).trace/2).re=0
    have h0:=hdiv.1
    change (P*M 0).trace/2=0 at h0
    rw [h0];rfl
  · have hd:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hdiv.2
    change HasDerivAt (fun t=>((P*M t).trace/2).re) 0 0
    convert hd using 1 <;> first | rfl | simp

variable {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf} (V:VertexVariation R)
def nativeSinh (e:Face) (t:ℝ):ℝ := realS (nativeRatio V e t)
lemma nativeSinh_smooth (e:Face) : DifferentiableAt ℝ (nativeSinh V e) 0 := by
  unfold nativeSinh realS
  have h:= (nativeRatio_smooth V e).differentiableAt (by norm_num)
  exact (h.sub (h.inv (nativeRatio_pos V e).ne')).div_const 2

lemma bloch_trace_unit (x:Spinor) (hx:sizeSq x=1) : (blochMatrix x).trace=0 := by
  have hR : (rayMatrix x).trace=(sizeSq x:ℂ) := by
    simpa only [Matrix.one_mul,unit_action,herm_self_size] using trace_ray (1:Mat2) x
  rw [blochMatrix,hx,Complex.ofReal_one,div_one,Matrix.trace_sub,Matrix.trace_smul,hR,hx,Complex.ofReal_one]
  simp [Matrix.trace_fin_two]

lemma native_cosh_coeff (e:Face) :
    realC (nativeRatio V e 0)=pairCos f e.val.1 e.val.2 := by
  have hc : ∀ w,tangentGap (V.frames e.val.1 0) (V.frames e.val.2 0) (V.rays e 0) w=0 := by
    intro w;rw [V.frames0,V.frames0,V.rays0];exact R.angular e w
  have hP: sizeSq (V.front e 0)=1 := (V.unitFront e).self_of_nhds
  have hM := matrix_pair_from_wedge (V.frames e.val.1 0) (V.frames e.val.2 0)
    (V.ray_nonzero e) hP (V.unitBack e).self_of_nhds (V.ref_saturated e) hc
  have hBase := hM.1
  change nativeGramA V e 0=nativeExpected V e (V.front e 0) 0 at hBase
  have he := LQG.Continuum.EPRLNativeVertexHessian.actual_frame_cosh f hf e.val.1 e.val.2
  rw [←V.frames0 e.val.1,←V.frames0 e.val.2] at he
  change (nativeGramA V e 0).trace.re/2=pairCos f e.val.1 e.val.2 at he
  rw [hBase,nativeExpected,boostC_real,boostS_real,Matrix.trace_add,Matrix.trace_smul,
    Matrix.trace_smul,bloch_trace_unit _ hP] at he
  norm_num [Matrix.trace_fin_two,smul_eq_mul,Complex.mul_re] at he
  linarith

theorem nativeSinh_sq (e:Face) :
    nativeSinh V e 0^2=pairSin f e.val.1 e.val.2^2 := by
  have hr := nativeRatio_pos V e
  have hcs : realC (nativeRatio V e 0)^2-realS (nativeRatio V e 0)^2=1 := by
    unfold realC realS
    field_simp [hr.ne'] <;> ring
  rw [native_cosh_coeff V e] at hcs
  have hp := pair_cs f hf e.val.1 e.val.2 e.property
  unfold nativeSinh
  linarith
lemma nativeSinh_nonzero (e:Face) : nativeSinh V e 0≠0 := by
  intro h
  have hs:=nativeSinh_sq V e
  rw [h,zero_pow (by decide : (2:ℕ)≠0)] at hs
  have hc:=pair_cos_gt_one f hf e.val.1 e.val.2 e.property
  nlinarith [pair_cs f hf e.val.1 e.val.2 e.property]

lemma native_expected_read (e:Face) (t:ℝ) (x:Spinor) (hx:sizeSq x=1) (k:Fin 3) :
    normalRead k (nativeExpected V e x t)=nativeSinh V e t*boundaryAxis k x := by
  unfold nativeExpected nativeSinh
  rw [boostC_real,boostS_real]
  change normalRead k (realC (nativeRatio V e t) • (1:Mat2)+realS (nativeRatio V e t) • blochMatrix x)=_
  simp [map_add,read_identity,read_bloch _ hx,smul_eq_mul]

lemma native_rest_A_eq (e:Face) (t:ℝ) (k:Fin 3) :
    restAxis (V.frames e.val.1 t) k (boostGram (V.frames e.val.2 t))=normalRead k (nativeGramA V e t) := by
  unfold restAxis nativeGramA
  rw [LinearMap.comp_apply,rest_relative]
lemma native_rest_B_eq (e:Face) (t:ℝ) (k:Fin 3) :
    restAxis (V.frames e.val.2 t) k (boostGram (V.frames e.val.1 t))=normalRead k (nativeGramB V e t) := by
  unfold restAxis nativeGramB
  rw [LinearMap.comp_apply,rest_relative]

set_option maxHeartbeats 550000 in
theorem native_rest_sinh_rows (gamma:ℝ) (e:Face) (h:V.alignTangent e)
    (mixed:∀ w,deriv (fun t=>originalAngularProbe gamma (V.spin e t) (V.frames e.val.1 t)
      (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t) w) 0=0) (k:Fin 3) :
    (restAxis (V.frames e.val.1 0) k (boostGram (V.frames e.val.2 0))=nativeSinh V e 0*boundaryAxis k (V.front e 0)) ∧
    (restAxis (V.frames e.val.2 0) k (boostGram (V.frames e.val.1 0))=nativeSinh V e 0*boundaryAxis k (V.back e 0)) ∧
    HasDerivAt (fun t=>restAxis (V.frames e.val.1 t) k (boostGram (V.frames e.val.2 t))-
      nativeSinh V e t*boundaryAxis k (V.front e t)) 0 0 ∧
    HasDerivAt (fun t=>restAxis (V.frames e.val.2 t) k (boostGram (V.frames e.val.1 t))-
      nativeSinh V e t*boundaryAxis k (V.back e t)) 0 0 := by
  have hA:=zero_jet_normal_read k
    (fun t=>nativeGramA V e t-nativeExpected V e (V.front e t) t)
    (fun a b=>(native_actual_gram_coefficient_first V gamma e h mixed a b).1)
  have hB:=zero_jet_normal_read k
    (fun t=>nativeGramB V e t-nativeExpected V e (V.back e t) t)
    (fun a b=>(native_actual_gram_coefficient_first V gamma e h mixed a b).2)
  have hAe : (fun t=>restAxis (V.frames e.val.1 t) k (boostGram (V.frames e.val.2 t))-
      nativeSinh V e t*boundaryAxis k (V.front e t))=ᶠ[𝓝 0]
      (fun t=>normalRead k (nativeGramA V e t-nativeExpected V e (V.front e t) t)) := by
    filter_upwards [V.unitFront e] with t ht
    rw [native_rest_A_eq V e t k,map_sub,native_expected_read V e t _ ht]
  have hBe : (fun t=>restAxis (V.frames e.val.2 t) k (boostGram (V.frames e.val.1 t))-
      nativeSinh V e t*boundaryAxis k (V.back e t))=ᶠ[𝓝 0]
      (fun t=>normalRead k (nativeGramB V e t-nativeExpected V e (V.back e t) t)) := by
    filter_upwards [V.unitBack e] with t ht
    rw [native_rest_B_eq V e t k,map_sub,native_expected_read V e t _ ht]
  refine ⟨sub_eq_zero.mp (hAe.self_of_nhds.trans hA.1),
    sub_eq_zero.mp (hBe.self_of_nhds.trans hB.1),hA.2.congr_of_eventuallyEq hAe,hB.2.congr_of_eventuallyEq hBe⟩

/-- Actual native FaceSinhJet supplied by the original mixed
CP1 and real alignment conditions. Every weighted rest row of the
prior conormal construction is now an actual proved consequence. -/
def actual_native_faceSinhJet (gamma:ℝ) (align:∀ e,V.alignTangent e)
    (mixed:∀ e w,deriv (fun t=>originalAngularProbe gamma (V.spin e t) (V.frames e.val.1 t)
      (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t) w) 0=0) :
    FaceSinhJet V where
  s := nativeSinh V
  smooth := nativeSinh_smooth V
  nonzero := nativeSinh_nonzero V
  left0 e k := (native_rest_sinh_rows V gamma e (align e) (mixed e) k).1
  right0 e k := (native_rest_sinh_rows V gamma e (align e) (mixed e) k).2.1
  leftJet e k := (native_rest_sinh_rows V gamma e (align e) (mixed e) k).2.2.1
  rightJet e k := (native_rest_sinh_rows V gamma e (align e) (mixed e) k).2.2.2

theorem actual_faceSinh_sq (gamma:ℝ) (align:∀ e,V.alignTangent e)
    (mixed:∀ e w,deriv (fun t=>originalAngularProbe gamma (V.spin e t) (V.frames e.val.1 t)
      (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t) w) 0=0)
    (e:Face) : ((actual_native_faceSinhJet V gamma align mixed).s e 0)^2=
      pairSin f e.val.1 e.val.2^2 := nativeSinh_sq V e

#print axioms nativeSinh_sq
#print axioms native_rest_sinh_rows
#print axioms actual_native_faceSinhJet
#print axioms actual_faceSinh_sq
end
end LQG.Continuum.EPRLNativeFaceSinhJet
