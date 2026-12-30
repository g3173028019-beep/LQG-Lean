import LQG.Continuum.EPRLNativeGramDerivative

/-! Final original native relative-Gram coefficient extraction:
source and sink use the same actual CP1 norm ratio and their actual
opposite coherent normals. The aligned retraction is only an
intermediate calculation preserving the original first jets. -/
namespace LQG.Continuum.EPRLNativeGramCoefficient
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeBivectorMatching
open LQG.Continuum.EPRLNativeBivectorDerivative
open LQG.Continuum.EPRLNativeGramDefect
open LQG.Continuum.EPRLNativeGramDerivative
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeMixedTangents
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLOriginalRealLoss
open LQG.Continuum.EPRLOriginalAngularLinearization
open Complex Filter Matrix
open scoped Matrix Topology ComplexConjugate
set_option maxHeartbeats 400000

lemma bloch_jet_transfer {x y : ℝ→Spinor} {δ : Spinor}
    (hx:HasDerivAt x δ 0) (hy:HasDerivAt y δ 0) (h0:y 0=x 0)
    (hux:∀ᶠ t in 𝓝 0,sizeSq (x t)=1) (huy:∀ᶠ t in 𝓝 0,sizeSq (y t)=1)
    (a b:Fin 2) :
    ZeroJet (fun t=>blochMatrix (x t) a b-blochMatrix (y t) a b) := by
  obtain ⟨v,h1,h2⟩:=actual_bivector_first_jet (j:=fun _=>1) (X:=fun _=>1)
    contDiffAt_const (fun _ _=>contDiffAt_const) hx hy h0 hux huy a b
  have h := ((h1.sub h2).const_mul (-Complex.I))
  refine ⟨by
    change blochMatrix (x 0) a b-blochMatrix (y 0) a b=0
    rw [h0,sub_self],?_⟩
  convert h using 1
  · funext t
    simp [actualTransportedBivector,conjugate,Matrix.smul_apply,smul_eq_mul]
    ring_nf
    simp [Complex.I_sq,sub_eq_add_neg]
  · ring

lemma actual_ratio_reverse (X Y : Frame) (z : Spinor) :
    relativeRatio Y X z=(relativeRatio X Y z)⁻¹ := by
  unfold relativeRatio
  simp [div_eq_mul_inv,mul_comm]
lemma boostC_inverse (r : ℝ) : boostC r⁻¹=boostC r := by
  unfold boostC
  rw [Complex.ofReal_inv,inv_inv]
  ring
lemma boostS_inverse (r : ℝ) : boostS r⁻¹= -boostS r := by
  unfold boostS
  rw [Complex.ofReal_inv,inv_inv]
  ring

variable {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf} (V:VertexVariation R)

def nativeRatio (e:Face) (t:ℝ) : ℝ := relativeRatio (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t)
def nativeGramA (e:Face) (t:ℝ) : Mat2 := boostGram ((V.frames e.val.1 t)⁻¹*(V.frames e.val.2 t))
def nativeGramB (e:Face) (t:ℝ) : Mat2 := boostGram ((V.frames e.val.2 t)⁻¹*(V.frames e.val.1 t))
def nativeExpected (e:Face) (x:Spinor) (t:ℝ) : Mat2 :=
  boostC (nativeRatio V e t) • (1:Mat2)+boostS (nativeRatio V e t) • blochMatrix x

lemma nativeRatio_smooth (e:Face) :
    ContDiffAt ℝ 2 (nativeRatio V e) 0 := by
  unfold nativeRatio relativeRatio
  exact (spin_size_smooth (transported_smooth (V.frameSmooth e.val.2) (V.raySmooth e))).div
    (spin_size_smooth (transported_smooth (V.frameSmooth e.val.1) (V.raySmooth e)))
    (sizeSq_pos (transport_ne_zero _ (V.ray_nonzero e))).ne'
lemma nativeRatio_pos (e:Face) : 0<nativeRatio V e 0 :=
  div_pos (sizeSq_pos (transport_ne_zero _ (V.ray_nonzero e)))
    (sizeSq_pos (transport_ne_zero _ (V.ray_nonzero e)))

lemma nativeBoostS_diff (e:Face) :
    DifferentiableAt ℝ (fun t=>boostS (nativeRatio V e t)) 0 := by
  have hr : DifferentiableAt ℝ (fun t=>(nativeRatio V e t:ℂ)) 0 :=
    Complex.ofRealCLM.differentiableAt.comp 0 ((nativeRatio_smooth V e).differentiableAt (by norm_num))
  have hr0 : (nativeRatio V e 0:ℂ)≠0 := by exact_mod_cast (nativeRatio_pos V e).ne'
  exact (hr.sub (hr.inv hr0)).div_const 2

lemma native_dual_zeroJet (gamma:ℝ) (e:Face) (h:V.alignTangent e)
    (mixed:∀ w,deriv (fun t=>originalAngularProbe gamma (V.spin e t) (V.frames e.val.1 t)
      (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t) w) 0=0) :
    ZeroSpinJet (dualGap V e) := by
  constructor
  · refine ⟨by
      change (dualGap V e 0).1=0
      rw [native_dualGap_zero V e];rfl,?_⟩
    simpa [spinComp] using native_dualGap_derivative V gamma e h mixed 0
  · refine ⟨by
      change (dualGap V e 0).2=0
      rw [native_dualGap_zero V e];rfl,?_⟩
    simpa [spinComp] using native_dualGap_derivative V gamma e h mixed 1

lemma native_aligned_gram_A (gamma:ℝ) (e:Face) (h:V.alignTangent e)
    (mixed:∀ w,deriv (fun t=>originalAngularProbe gamma (V.spin e t) (V.frames e.val.1 t)
      (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t) w) 0=0)
    (a b:Fin 2) :
    ZeroJet (fun t=>(nativeGramA V e t-nativeExpected V e (frontAligned V e t) t) a b) := by
  have hgap := native_dual_zeroJet V gamma e h mixed
  have hJ:=actual_relative_gram_residual_first (V.frameSmooth e.val.1) (V.frameSmooth e.val.2)
    (V.raySmooth e) (V.ray_nonzero e) hgap a b
  apply hJ.congr
  filter_upwards [(front_alignment V e h).2.2] with t ht
  unfold nativeGramA nativeExpected gramIdeal nativeRatio
  rw [bloch_aligned ht.1 ht.2]
  rfl

lemma native_aligned_gram_B (gamma:ℝ) (e:Face) (h:V.alignTangent e)
    (mixed:∀ w,deriv (fun t=>originalAngularProbe gamma (V.spin e t) (V.frames e.val.1 t)
      (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t) w) 0=0)
    (a b:Fin 2) :
    ZeroJet (fun t=>(nativeGramB V e t-nativeExpected V e (backAligned V e t) t) a b) := by
  have hgap := native_dual_zeroJet V gamma e h mixed
  have hrev : ZeroSpinJet (fun t=>dualSpinor (V.frames e.val.2 t) (V.rays e t)-
      dualSpinor (V.frames e.val.1 t) (V.rays e t)) := by
    constructor
    · apply hgap.1.neg.congr
      filter_upwards with t
      unfold dualGap
      simp <;> ring
    · apply hgap.2.neg.congr
      filter_upwards with t
      unfold dualGap
      simp <;> ring
  have hJ:=actual_relative_gram_residual_first (V.frameSmooth e.val.2) (V.frameSmooth e.val.1)
    (V.raySmooth e) (V.ray_nonzero e) hrev a b
  apply hJ.congr
  filter_upwards [(back_alignment V e h).2.2] with t ht
  have he:=bloch_aligned ((sizeSq_antipode _).trans ht.1) ht.2
  rw [blochMatrix_antipode (unit_nonzero ht.1)] at he
  change -blochMatrix (backAligned V e t)=blochMatrix (transport (V.frames e.val.2 t) (V.rays e t)) at he
  unfold nativeGramB nativeExpected gramIdeal nativeRatio
  rw [actual_ratio_reverse,boostC_inverse,boostS_inverse,←he]
  simp only [smul_neg,neg_smul]

/-- Both original source and original sink relative Gram expansions
agree at value and first derivative with the same actual signed
rapidity coefficients, in their own original Pauli coherent normals.
This is the genuine non-diagonal native rest-frame coefficient
extraction required by conormal reconstruction. -/
theorem native_actual_gram_coefficient_first (gamma:ℝ) (e:Face) (h:V.alignTangent e)
    (mixed:∀ w,deriv (fun t=>originalAngularProbe gamma (V.spin e t) (V.frames e.val.1 t)
      (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t) w) 0=0)
    (a b:Fin 2) :
    ZeroJet (fun t=>(nativeGramA V e t-nativeExpected V e (V.front e t) t) a b) ∧
    ZeroJet (fun t=>(nativeGramB V e t-nativeExpected V e (V.back e t) t) a b) := by
  have hX := ((V.frontSmooth e).differentiableAt (by norm_num)).hasDerivAt
  have hY := ((V.backSmooth e).differentiableAt (by norm_num)).hasDerivAt
  have hXA:=bloch_jet_transfer hX (front_alignment V e h).2.1 (front_alignment V e h).1
    (V.unitFront e) ((front_alignment V e h).2.2.mono (fun t ht=>ht.1)) a b
  have hYB:=bloch_jet_transfer hY (back_alignment V e h).2.1 (back_alignment V e h).1
    (V.unitBack e) ((back_alignment V e h).2.2.mono (fun t ht=>ht.1)) a b
  have hS:=nativeBoostS_diff V e
  constructor
  · apply ((native_aligned_gram_A V gamma e h mixed a b).sub
      (ZeroJet.left_mul hS hXA)).congr
    filter_upwards with t
    unfold nativeExpected
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  · apply ((native_aligned_gram_B V gamma e h mixed a b).sub
      (ZeroJet.left_mul hS hYB)).congr
    filter_upwards with t
    unfold nativeExpected
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring

#print axioms native_actual_gram_coefficient_first
end
end LQG.Continuum.EPRLNativeGramCoefficient
