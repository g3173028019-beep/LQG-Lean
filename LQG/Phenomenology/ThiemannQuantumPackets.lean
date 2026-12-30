import LQG.Phenomenology.ThiemannQuantumSuppression
import Mathlib.MeasureTheory.Function.L2Space

/-! # Physical positive-frequency packets in the Thiemann-regularized model
We use the dk inner product of arXiv:1906.05315v1 (49)–(52), not the
Jacobi weight of sLQC. For a packet above K the relative reflected ray
differs from the high-k extension phase by at most 2 exp(-πK) in norm. -/
namespace LQG.Phenomenology.ThiemannQuantum
open MeasureTheory Filter Set Complex
open scoped ComplexConjugate
noncomputable section

abbrev momMeasure:Measure ℝ := volume.restrict (Ioi (0:ℝ))
abbrev Packet:=Lp ℂ 2 momMeasure
def multiplier(b k:ℝ):ℂ:=mob (qMode k) (highPhase b)

theorem mult_measurable (b:ℝ):Measurable (multiplier b):=by unfold multiplier mob qMode;fun_prop
theorem mult_mod {k:ℝ}(hk:0<k)(b:ℝ):‖multiplier b k‖=1:=by
  rw [multiplier,←reflection_formula hk];exact reflection_unit hk b

theorem packet_mem (b:ℝ)(f:Packet):MemLp (fun k=>multiplier b k*f k) 2 momMeasure:=by
  apply (Lp.memLp f).congr_norm ((mult_measurable b).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with k hk
  change ‖f k‖=‖multiplier b k*f k‖
  rw [norm_mul,mult_mod hk,one_mul]

def reflected (b:ℝ)(f:Packet):Packet:=(packet_mem b f).toLp _

theorem reflected_ae (b:ℝ)(f:Packet):(reflected b f:ℝ→ℂ)=ᵐ[momMeasure] fun k=>multiplier b k*f k:=(packet_mem b f).coeFn_toLp

theorem packet_norm (b:ℝ)(f:Packet):‖reflected b f‖=‖f‖:=by
  rw [reflected,Lp.norm_toLp,Lp.norm_def];congr 1
  apply eLpNorm_congr_norm_ae (packet_mem b f).aestronglyMeasurable (Lp.aestronglyMeasurable f)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with k hk
  rw [norm_mul,mult_mod hk,one_mul]

/-- A hard *support* threshold, not an assumption about a mean momentum. -/
theorem high_pass {K:ℝ}(b:ℝ)(f:Packet)
    (hs:∀ᵐ k ∂momMeasure,k<K→f k=0):‖reflected b f-highPhase b • f‖≤2*qMode K*‖f‖:=by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hs,ae_restrict_mem (μ:=volume) measurableSet_Ioi,reflected_ae b f,Lp.coeFn_sub (reflected b f) (highPhase b • f),Lp.coeFn_smul (highPhase b) f] with k h hk p e g
  rw [e,Pi.sub_apply,p,g,Pi.smul_apply,smul_eq_mul,←sub_mul,norm_mul]
  by_cases z:k<K
  · simp [h z]
  · have d:qMode k≤qMode K:=Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt z) Real.pi_pos.le])
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change ‖mob _ _-_‖≤_
    exact (sharp_bound (q_bounds hk).1.le (q_bounds hk).2 (hp_unit b)).trans (by linarith)

/-- The transformed phase distinguishes different positive momenta unless
the extension is one of the two constant-reflection choices. -/
theorem multiplier_injective (b:ℝ)(h:(highPhase b)^2≠1):InjOn (multiplier b) (Ioi 0):=by
  intro x hx y hy eq
  let r:=highPhase b
  have Dx:=mob_den (q_bounds hx).1.le (q_bounds hx).2 (hp_unit b)
  have Dy:=mob_den (q_bounds hy).1.le (q_bounds hy).2 (hp_unit b)
  change (r+qMode x)/(1+(qMode x:ℂ)*r)=(r+qMode y)/(1+(qMode y:ℂ)*r) at eq
  have m:((qMode x:ℂ)-(qMode y:ℂ))*(1-r^2)=0:=by
    have f:=(div_eq_div_iff Dx Dy).mp eq
    change (r+(qMode x:ℂ))*(1+(qMode y:ℂ)*r)=(r+(qMode y:ℂ))*(1+(qMode x:ℂ)*r) at f
    linear_combination f
  have v:=sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_right (sub_ne_zero.mpr (Ne.symm h)))
  have w: -Real.pi*x= -Real.pi*y:=Real.exp_injective (Complex.ofReal_injective v)
  exact mul_left_cancel₀ (neg_ne_zero.mpr Real.pi_ne_zero) w

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.high_pass
#print axioms LQG.Phenomenology.ThiemannQuantum.multiplier_injective
