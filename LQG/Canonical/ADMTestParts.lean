import LQG.Canonical.ADMLinearScalar
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Twice integrate the *actual* coordinate derivative of the ADM scalar
against a compactly supported lapse on ℝ³. Falloff is only required of the
test, not of the metric variation. -/
namespace LQG.Canonical.ADMVariation
open Matrix Vendor.Lightlike MeasureTheory
noncomputable section

theorem pd_c {f:V3→ℝ} (h:ContDiff ℝ 1 f) (i:Coord) : Continuous (pd i f) :=
  ((h.fderiv_right (m:=0) (by norm_num)).continuous).clm_apply continuous_const
theorem pd_one {f:V3→ℝ} (h:ContDiff ℝ 2 f) (i:Coord) : ContDiff ℝ 1 (pd i f) :=
  (h.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
theorem d2_c {f:V3→ℝ} (h:ContDiff ℝ 2 f) (i j:Coord) : Continuous (d2 f i j) :=
  pd_c (pd_one h j) i
theorem pd_compact {f:V3→ℝ} (h:HasCompactSupport f) (i:Coord) : HasCompactSupport (pd i f) :=
  h.fderiv_apply ℝ _
theorem d2_compact {f:V3→ℝ} (h:HasCompactSupport f) (i j:Coord) : HasCompactSupport (d2 f i j) :=
  pd_compact (pd_compact h j) i

theorem test_integ (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {f g:V3→ℝ}
    (hf:Continuous f) (hg:Continuous g) (c:HasCompactSupport f) :
    Integrable (fun x=>f x*g x) μ := (hf.mul hg).integrable_of_hasCompactSupport c.mul_right

theorem one_parts (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {f g:V3→ℝ} (a:Coord)
    (hf:ContDiff ℝ 1 f) (hg:ContDiff ℝ 1 g) (c:HasCompactSupport f) :
    (∫ x,f x*pd a g x ∂μ)= -(∫ x,pd a f x*g x ∂μ) :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (test_integ μ (pd_c hf a) hg.continuous (pd_compact c a))
    (test_integ μ hf.continuous (pd_c hg a) c) (test_integ μ hf.continuous hg.continuous c)
    (fun x _=>hf.differentiable (by norm_num) x) (fun x _=>hg.differentiable (by norm_num) x)

theorem two_parts (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {f g:V3→ℝ} (a b:Coord)
    (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g) (c:HasCompactSupport f) :
    (∫ x,f x*d2 g a b x ∂μ)=∫ x,d2 f b a x *g x ∂μ := by
  change (∫ x,f x*pd a (pd b g) x ∂μ)=∫ x,pd b (pd a f) x*g x ∂μ
  rw [one_parts μ a (hf.of_le (by norm_num)) (pd_one hg b) c,
    one_parts μ b (pd_one hf a) (hg.of_le (by norm_num)) (pd_compact c a),neg_neg]

def adjScalar (N:V3→ℝ) (B:Tensor) (x:V3) := ∑a,∑b,
  (d2 N b a x*B x a b-d2 N a a x*B x b b)

theorem linear_integ (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {N:V3→ℝ} {B:Tensor}
    (hf:ContDiff ℝ 2 N) (hb:regular B) (c:HasCompactSupport N) :
    Integrable (fun x=>N x*linearScalar B x) μ := by
  apply test_integ μ hf.continuous _ c
  exact continuous_finsetSum _ fun a _=>continuous_finsetSum _ fun b _=>
    (d2_c (hb a b) a b).sub (d2_c (hb b b) a a)

theorem pair_with_lapse (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {N:V3→ℝ} {B:Tensor}
    (hf:ContDiff ℝ 2 N) (hb:regular B) (c:HasCompactSupport N) :
    (∫ x,N x*linearScalar B x ∂μ)=∫ x,adjScalar N B x ∂μ := by
  let U (a b i j:Coord) (x:V3):=N x*d2 (fun y=>B y i j) a b x
  let V (a b i j:Coord) (x:V3):=d2 N b a x *B x i j
  have ui (a b i j:Coord) : Integrable (U a b i j) μ :=test_integ μ hf.continuous (d2_c (hb i j) _ _) c
  have vi (a b i j:Coord) : Integrable (V a b i j) μ :=test_integ μ (d2_c hf _ _) (hb i j).continuous (d2_compact c _ _)
  have term (a b i j:Coord) : (∫ x,U a b i j x ∂μ)=∫x,V a b i j x ∂μ := two_parts μ a b hf (hb i j) c
  have expand (x:V3) : N x*linearScalar B x=∑a,∑b,(U a b a b x-U a a b b x) := by
    simp [linearScalar,U,Finset.mul_sum,mul_sub]
  simp_rw [expand]; unfold adjScalar
  change (∫ x,∑a,∑b,(U a b a b x-U a a b b x) ∂μ)=∫ x,∑a,∑b,(V a b a b x-V a a b b x) ∂μ
  have hU (a:Coord) : Integrable (fun x=>∑ b,(U a b a b x-U a a b b x)) μ :=
    integrable_finsetSum _ (fun b _=>(ui _ _ _ _).sub (ui _ _ _ _))
  have hV (a:Coord) : Integrable (fun x=>∑ b,(V a b a b x-V a a b b x)) μ :=
    integrable_finsetSum _ (fun b _=>(vi _ _ _ _).sub (vi _ _ _ _))
  rw [integral_finsetSum _ (fun a _=>hU a),integral_finsetSum _ (fun a _=>hV a)]
  apply Finset.sum_congr rfl; intro a ha
  have A (b:Coord) : Integrable (fun x=>U a b a b x-U a a b b x) μ := (ui _ _ _ _).sub (ui _ _ _ _)
  have B (b:Coord) : Integrable (fun x=>V a b a b x-V a a b b x) μ := (vi _ _ _ _).sub (vi _ _ _ _)
  rw [integral_finsetSum _ (fun b _=>A b),integral_finsetSum _ (fun b _=>B b)]
  apply Finset.sum_congr rfl; intro b hb
  rw [integral_sub (ui _ _ _ _) (ui _ _ _ _),integral_sub (vi _ _ _ _) (vi _ _ _ _),term,term]

#print axioms pair_with_lapse
end
end LQG.Canonical.ADMVariation
