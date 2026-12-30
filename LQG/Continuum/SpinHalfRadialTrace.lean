import LQG.Continuum.SpinHalfRadialPrimitive
import LQG.Continuum.BoostPhysicalJets
/-! Exact zero-Immirzi noncompact magnetic trace in the *first physical*
(nonzero) spin, and positivity of every higher spin on the pure Cartan ray.
Rapidity R denotes the relative boost, so the chart has frames ±R/2. -/
noncomputable section
open Real Set MeasureTheory Finset
open LQG.SpinFoam.Magnetic
namespace LQG.Continuum.BoostRadial
open BoostJet
def positiveKernel (r:ℝ)(n k:ℕ)(t:ℝ):ℝ:=
  (n.choose k:ℝ)*t^k/(productSize (separation r) t*(Real.sqrt (productSize (separation r) t))^n)
def positiveMode (r:ℝ)(n k:ℕ):ℝ:=((n:ℝ)+1)*∫t in Ioi (0:ℝ),positiveKernel r n k t
def positiveTrace (R:ℝ)(n:ℕ):ℝ:=(∑k:Fin (n+1),positiveMode (R/2) n k.val)/((n:ℝ)+1)
theorem actual_gamma_zero (R:ℝ)(n k:ℕ):transfer 0 R n k=(positiveMode (R/2) n k:ℂ):=by
  simp only [transfer,rhoHan,zero_mul,zero_div,magneticTransfer]
  unfold positiveMode;push_cast;congr 1;rw [←integral_complex_ofReal]
  apply integral_congr_ae;apply Filter.Eventually.of_forall;intro t
  unfold magIntegrand weight positiveKernel;simp;ring
theorem mode_nonneg (r:ℝ)(n k:ℕ):0 ≤ positiveMode r n k:=by
  unfold positiveMode;apply mul_nonneg (by positivity)
  apply setIntegral_nonneg measurableSet_Ioi;intro t ht;have T:0<t:=ht;have p:=productSize_pos (sep_nonneg r) T.le;unfold positiveKernel;positivity
theorem trace_nonneg (R:ℝ)(n:ℕ):0 ≤ positiveTrace R n:=div_nonneg (Finset.sum_nonneg (fun k _=>mode_nonneg _ _ _)) (by positivity)
theorem half_int (r:ℝ){k:ℕ}(hk:k ≤ 1):IntegrableOn (positiveKernel r 1 k) (Ioi 0):=by
  have I:=(full_radial (sep_nonneg r)).1
  apply I.mono'
  · apply Measurable.aestronglyMeasurable;unfold positiveKernel productSize;fun_prop
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have T:0<t:=ht;have P:=productSize_pos (sep_nonneg r) T.le
    have q:0 ≤ positiveKernel r 1 k t:=by unfold positiveKernel;positivity
    rw [Real.norm_of_nonneg q];unfold positiveKernel rad
    simp only [pow_one];apply div_le_div_of_nonneg_right _ (by positivity);interval_cases k <;>norm_num <;>linarith
theorem half_trace_all_rapidity (R:ℝ):positiveTrace R 1=1/(Real.cosh (R/2))^2:=by
  let r:=R/2
  have T:(∫t in Ioi (0:ℝ),positiveKernel r 1 0 t)+(∫t in Ioi (0:ℝ),positiveKernel r 1 1 t)=4/(4+separation r):=by
    rw [←integral_add (half_int r (by decide)) (half_int r (by decide)),←(full_radial (sep_nonneg r)).2]
    apply integral_congr_ae;apply Filter.Eventually.of_forall;intro t
    unfold positiveKernel rad;norm_num;ring
  change ((∑k:Fin 2,positiveMode r 1 k.val)/((1:ℝ)+1))=_
  rw [Fin.sum_univ_two];unfold positiveMode;norm_num
  have e:4+separation r=4*(Real.cosh r)^2:=by
    unfold separation;rw [Real.cosh_two_mul];linear_combination (-2)*(Real.cosh_sq_sub_sinh_sq r)
  rw [e] at T
  have v:4/(4*(Real.cosh r)^2)=((Real.cosh r)^2)⁻¹:=by field_simp [(Real.cosh_pos r).ne']
  rw [v] at T;change _=((Real.cosh r)^2)⁻¹;linear_combination T
#print axioms half_trace_all_rapidity
end LQG.Continuum.BoostRadial
