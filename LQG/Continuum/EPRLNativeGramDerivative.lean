import LQG.Continuum.EPRLNativeGramDefect
import LQG.Continuum.EPRLNativeBivectorSimplicityDerivative

/-! Actual relative Gram first jet induced by the native mixed CP1
radical. The exact residual formula is linear in the original
dual-column gap. The zero first jet is propagated through the real,
smooth, original SL2C frame coefficients. -/
namespace LQG.Continuum.EPRLNativeGramDerivative
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeBivectorMatching
open LQG.Continuum.EPRLNativeBivectorDerivative
open LQG.Continuum.EPRLNativeGramDefect
open LQG.Continuum.EPRLOriginalRealLoss
open Filter Complex Matrix
open scoped Matrix Topology ComplexConjugate
set_option maxHeartbeats 400000

def ZeroJet (f : ℝ→ℂ) : Prop := f 0=0 ∧ HasDerivAt f 0 0
def ZeroSpinJet (f : ℝ→Spinor) : Prop := ZeroJet (fun t=>(f t).1) ∧ ZeroJet (fun t=>(f t).2)
def SmoothSpin (f : ℝ→Spinor) : Prop :=
  DifferentiableAt ℝ (fun t=>(f t).1) 0 ∧ DifferentiableAt ℝ (fun t=>(f t).2) 0
def SmoothMat (A : ℝ→Mat2) : Prop := ∀ a b,DifferentiableAt ℝ (fun t=>A t a b) 0

lemma ZeroJet.congr {f g : ℝ→ℂ} (h : ZeroJet f) (he : g=ᶠ[𝓝 0]f) : ZeroJet g :=
  ⟨he.self_of_nhds.trans h.1,h.2.congr_of_eventuallyEq he⟩
lemma ZeroJet.add {f g : ℝ→ℂ} (hf:ZeroJet f) (hg:ZeroJet g) :
    ZeroJet (fun t=>f t+g t) := by
  refine ⟨by simp [hf.1,hg.1],?_⟩
  convert hf.2.add hg.2 using 1 <;> first | rfl | simp
lemma ZeroJet.neg {f : ℝ→ℂ} (hf:ZeroJet f) : ZeroJet (fun t=>-f t) :=
  by
  refine ⟨by simp [hf.1],?_⟩
  convert hf.2.neg using 1 <;> first | rfl | simp
lemma ZeroJet.sub {f g : ℝ→ℂ} (hf:ZeroJet f) (hg:ZeroJet g) :
    ZeroJet (fun t=>f t-g t) := by
  refine ⟨by simp [hf.1,hg.1],?_⟩
  convert hf.2.sub hg.2 using 1 <;> first | rfl | simp
lemma ZeroJet.conju {f : ℝ→ℂ} (hf:ZeroJet f) : ZeroJet (fun t=>conj (f t)) := by
  refine ⟨by simp [hf.1],?_⟩
  have h:=Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hf.2
  convert h using 1 <;> first | rfl | simp
lemma ZeroJet.left_mul {f g : ℝ→ℂ} (hf:DifferentiableAt ℝ f 0) (hg:ZeroJet g) :
    ZeroJet (fun t=>f t*g t) := by
  refine ⟨by simp [hg.1],?_⟩
  convert hf.hasDerivAt.mul hg.2 using 1 <;> first | rfl | simp [hg.1]
lemma ZeroJet.right_mul {f g : ℝ→ℂ} (hf:ZeroJet f) (hg:DifferentiableAt ℝ g 0) :
    ZeroJet (fun t=>f t*g t) := by
  refine ⟨by simp [hf.1],?_⟩
  convert hf.2.mul hg.hasDerivAt using 1 <;> first | rfl | simp [hf.1]

lemma zero_act (A : ℝ→Mat2) (v : ℝ→Spinor) (hA:SmoothMat A) (hv:ZeroSpinJet v) :
    ZeroSpinJet (fun t=>act (A t) (v t)) := by
  unfold ZeroSpinJet act
  exact ⟨(ZeroJet.left_mul (hA 0 0) hv.1).add (ZeroJet.left_mul (hA 0 1) hv.2),
    (ZeroJet.left_mul (hA 1 0) hv.1).add (ZeroJet.left_mul (hA 1 1) hv.2)⟩
lemma zero_scale_left {c : ℝ→ℂ} {v : ℝ→Spinor} (hc:DifferentiableAt ℝ c 0) (hv:ZeroSpinJet v) :
    ZeroSpinJet (fun t=>scale (c t) (v t)) := ⟨ZeroJet.left_mul hc hv.1,ZeroJet.left_mul hc hv.2⟩
lemma zero_scale_right {c : ℝ→ℂ} {v : ℝ→Spinor} (hc:ZeroJet c) (hv:SmoothSpin v) :
    ZeroSpinJet (fun t=>scale (c t) (v t)) := ⟨hc.right_mul hv.1,hc.right_mul hv.2⟩
lemma zero_spin_sub {v w : ℝ→Spinor} (hv:ZeroSpinJet v) (hw:ZeroSpinJet w) :
    ZeroSpinJet (fun t=>v t-w t) := ⟨hv.1.sub hw.1,hv.2.sub hw.2⟩
lemma zero_spin_antipode {v : ℝ→Spinor} (hv:ZeroSpinJet v) :
    ZeroSpinJet (fun t=>antipode (v t)) := ⟨hv.2.conju.neg,hv.1.conju⟩
lemma smooth_spin_antipode {v : ℝ→Spinor} (hv:SmoothSpin v) :
    SmoothSpin (fun t=>antipode (v t)) :=
  ⟨(Complex.conjCLE.differentiableAt.comp 0 hv.2).neg,Complex.conjCLE.differentiableAt.comp 0 hv.1⟩
lemma zero_herm_right {v w : ℝ→Spinor} (hv:SmoothSpin v) (hw:ZeroSpinJet w) :
    ZeroJet (fun t=>herm (v t) (w t)) :=
  (ZeroJet.left_mul (Complex.conjCLE.differentiableAt.comp 0 hv.1) hw.1).add
    (ZeroJet.left_mul (Complex.conjCLE.differentiableAt.comp 0 hv.2) hw.2)
lemma zero_cross_left {v w : ℝ→Spinor} (hv:ZeroSpinJet v) (hw:SmoothSpin w)
    (a b : Fin 2) : ZeroJet (fun t=>crossMatrix (v t) (w t) a b) := by
  fin_cases a <;> fin_cases b
  · exact hv.1.right_mul (Complex.conjCLE.differentiableAt.comp 0 hw.1)
  · exact hv.1.right_mul (Complex.conjCLE.differentiableAt.comp 0 hw.2)
  · exact hv.2.right_mul (Complex.conjCLE.differentiableAt.comp 0 hw.1)
  · exact hv.2.right_mul (Complex.conjCLE.differentiableAt.comp 0 hw.2)

lemma actual_invFrame_smooth {X:ℝ→Frame} (hX:∀ a b,DifferentiableAt ℝ (fun t=>(X t).val a b) 0) :
    SmoothMat (fun t=>(X t)⁻¹.val) := by
  intro a b
  fin_cases a <;> fin_cases b
  · simpa [Matrix.SpecialLinearGroup.coe_inv,adjugate_fin_two] using hX 1 1
  · simpa [Matrix.SpecialLinearGroup.coe_inv,adjugate_fin_two] using (hX 0 1).neg
  · simpa [Matrix.SpecialLinearGroup.coe_inv,adjugate_fin_two] using (hX 1 0).neg
  · simpa [Matrix.SpecialLinearGroup.coe_inv,adjugate_fin_two] using hX 0 0
lemma smooth_mat_mul {A B : ℝ→Mat2} (hA:SmoothMat A) (hB:SmoothMat B) :
    SmoothMat (fun t=>A t*B t) := by
  intro a b
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((hA a 0).mul (hB 0 b)).add ((hA a 1).mul (hB 1 b))
lemma smooth_mat_adj {A : ℝ→Mat2} (hA:SmoothMat A) :
    SmoothMat (fun t=>(A t)ᴴ) := by
  intro a b
  exact Complex.conjCLE.differentiableAt.comp 0 (hA b a)
lemma smooth_mat_adjugate {A : ℝ→Mat2} (hA:SmoothMat A) :
    SmoothMat (fun t=>(A t).adjugate) := by
  intro a b
  fin_cases a <;> fin_cases b
  · simpa [adjugate_fin_two] using hA 1 1
  · simpa [adjugate_fin_two] using (hA 0 1).neg
  · simpa [adjugate_fin_two] using (hA 1 0).neg
  · simpa [adjugate_fin_two] using hA 0 0
lemma smooth_relative_gram {X Y : ℝ→Frame} (hX:∀ a b,DifferentiableAt ℝ (fun t=>(X t).val a b) 0)
    (hY:∀ a b,DifferentiableAt ℝ (fun t=>(Y t).val a b) 0) :
    SmoothMat (fun t=>boostGram ((X t)⁻¹*(Y t))) := by
  have hG:SmoothMat (fun t=>((X t)⁻¹*(Y t)).val) := smooth_mat_mul (actual_invFrame_smooth hX) hY
  exact smooth_mat_mul hG (smooth_mat_adj hG)

lemma zero_trace_residual {H : ℝ→Mat2} {v e : ℝ→Spinor} {r : ℝ→ℝ}
    (hH:SmoothMat H) (hv:ContDiffAt ℝ 2 v 0) (hr:DifferentiableAt ℝ r 0) (hr0:0<r 0)
    (hv0:v 0≠(0,0)) (he:ZeroSpinJet e) :
    ZeroJet (fun t=>traceResid (H t) (v t) (r t) (e t)) := by
  let Q:ℝ→Mat2:=fun t=>H t-(r t:ℂ) • (1:Mat2)
  have hrC:DifferentiableAt ℝ (fun t=>(r t:ℂ)) 0 := Complex.ofRealCLM.differentiableAt.comp 0 hr
  have hQ:SmoothMat Q:=by
    intro a b
    unfold Q
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    exact (hH a b).sub (hrC.mul_const _)
  have ha:=zero_act (fun t=>(Q t).adjugate) e (smooth_mat_adjugate hQ) he
  have hvs:SmoothSpin v:=⟨hv.fst.differentiableAt (by norm_num),hv.snd.differentiableAt (by norm_num)⟩
  have hN:ZeroJet (fun t=> -(herm (v t) (act (Q t).adjugate (e t)))) := (zero_herm_right hvs ha).neg
  have hs:DifferentiableAt ℝ (fun t=>(sizeSq (v t):ℂ)) 0 :=
    Complex.ofRealCLM.differentiableAt.comp 0 ((spin_size_smooth hv).differentiableAt (by norm_num))
  have hp := hrC.mul hs
  have hp0 : (fun t=>(r t:ℂ)*(sizeSq (v t):ℂ)) 0≠0 :=
    mul_ne_zero (by exact_mod_cast hr0.ne') (by exact_mod_cast (sizeSq_pos hv0).ne')
  unfold traceResid
  simp_rw [div_eq_mul_inv]
  exact hN.right_mul (hp.inv hp0)

/-- The zero first jet of the true dual gap removes the full
original relative Gram matrix residual in the true common ratio. -/
theorem actual_relative_gram_residual_first {X Y:ℝ→Frame} {z:ℝ→Spinor}
    (hX:∀ a b,ContDiffAt ℝ 2 (fun t=>(X t).val a b) 0)
    (hY:∀ a b,ContDiffAt ℝ 2 (fun t=>(Y t).val a b) 0)
    (hz:ContDiffAt ℝ 2 z 0) (hz0:z 0≠(0,0))
    (hGap:ZeroSpinJet (fun t=>dualSpinor (X t) (z t)-dualSpinor (Y t) (z t)))
    (a b : Fin 2) :
    ZeroJet (fun t=>(boostGram ((X t)⁻¹*(Y t))-
      gramIdeal (boostGram ((X t)⁻¹*(Y t))) (transport (X t) (z t)) (relativeRatio (X t) (Y t) (z t))) a b) := by
  let H : ℝ→Mat2:=fun t=>boostGram ((X t)⁻¹*(Y t))
  let v : ℝ→Spinor:=fun t=>transport (X t) (z t)
  let r : ℝ→ℝ:=fun t=>relativeRatio (X t) (Y t) (z t)
  let δ : ℝ→Spinor:=fun t=>eigenDefect (H t) (v t) (r t)
  have hv := transported_smooth hX hz
  have hv0 : v 0≠(0,0) := transport_ne_zero _ hz0
  have hy := transported_smooth hY hz
  have hy0 : transport (Y 0) (z 0)≠(0,0) := transport_ne_zero _ hz0
  have hr : DifferentiableAt ℝ r 0 :=
    ((spin_size_smooth hy).div (spin_size_smooth hv) (sizeSq_pos hv0).ne').differentiableAt (by norm_num)
  have hr0 : 0<r 0 := div_pos (sizeSq_pos hy0) (sizeSq_pos hv0)
  have hH : SmoothMat H := smooth_relative_gram
    (fun a b=>(hX a b).differentiableAt (by norm_num)) (fun a b=>(hY a b).differentiableAt (by norm_num))
  have hI := actual_invFrame_smooth (fun a b=>(hX a b).differentiableAt (by norm_num))
  have he := zero_act (fun t=>(X t)⁻¹.val) _ hI hGap
  have hB : DifferentiableAt ℝ (fun t=> -(sizeSq (transport (Y t) (z t)):ℂ)) 0 :=
    (Complex.ofRealCLM.differentiableAt.comp 0 ((spin_size_smooth hy).differentiableAt (by norm_num))).neg
  have hE := zero_scale_left hB he
  have hEq : δ=ᶠ[𝓝 0](fun t=>scale (-(sizeSq (transport (Y t) (z t)):ℂ))
      (act (X t)⁻¹.val (dualSpinor (X t) (z t)-dualSpinor (Y t) (z t)))) := by
    filter_upwards [hz.continuousAt.eventually_ne hz0] with t ht
    exact actual_gram_eigen_defect _ _ _ ht
  have hδ : ZeroSpinJet δ := ⟨hE.1.congr (hEq.mono (fun t h=>congrArg Prod.fst h)),
    hE.2.congr (hEq.mono (fun t h=>congrArg Prod.snd h))⟩
  let f : ℝ→Spinor:=fun t=>scale (traceResid (H t) (v t) (r t) (δ t)) (antipode (v t))-antipode (δ t)
  have ht := zero_trace_residual hH hv hr hr0 hv0 hδ
  have hvs : SmoothSpin v := ⟨hv.fst.differentiableAt (by norm_num),hv.snd.differentiableAt (by norm_num)⟩
  have hf : ZeroSpinJet f := zero_spin_sub (zero_scale_right ht (smooth_spin_antipode hvs))
    (zero_spin_antipode hδ)
  have hc := (zero_cross_left hδ hvs a b).add (zero_cross_left hf (smooth_spin_antipode hvs) a b)
  have hs : DifferentiableAt ℝ (fun t=>(sizeSq (v t):ℂ)⁻¹) 0 :=
    (Complex.ofRealCLM.differentiableAt.comp 0 ((spin_size_smooth hv).differentiableAt (by norm_num))).inv
      (by change ((sizeSq (v 0):ℝ):ℂ)≠0; exact_mod_cast (sizeSq_pos hv0).ne')
  have H0:=ZeroJet.left_mul hs hc
  apply H0.congr
  filter_upwards [hz.continuousAt.eventually_ne hz0] with t ht
  have hvN : v t≠(0,0) := transport_ne_zero _ ht
  have hrN : 0<r t := div_pos (sizeSq_pos (transport_ne_zero _ ht)) (sizeSq_pos hvN)
  have hHerm : (H t)ᴴ=H t := by simp [H,boostGram]
  have hDet : (H t).det=1 := boostGram_det _
  have he := actual_gram_residual_formula (H t) hHerm hDet (v t) hvN (r t) hrN
  exact congrArg (fun M:Mat2=>M a b) he

#print axioms actual_relative_gram_residual_first
end
end LQG.Continuum.EPRLNativeGramDerivative
