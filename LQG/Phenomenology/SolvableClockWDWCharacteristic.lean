import LQG.Phenomenology.SolvableClockFrontChange
import LQG.Phenomenology.SolvableClockSpectralMultiplier
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # Phase of a large-volume sLQC response, not just the front width
At each real momentum k the centered front characteristic converges to
Γ(1−ik), with no k→∞ assumption. Its variable is the exact exponentially
distributed quantile of the retarded impulse. This is a step towards the
stationary in/out Wheeler–DeWitt comparison of Kamiński–Pawłowski
(arXiv:1001.2663, §III), not a characteristic of a scalar-time POVM. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Front LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.SpectralDomain Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

theorem quantile_offset {v:ℝ}(hv:0<v):Tendsto (fun n=>timeQ n v-centerTime n) atTop (𝓝 (-Real.log v)):=by
  let z:=fun n=>inlet n v
  have pos(n:ℕ):0<z n:=div_pos hv (by positivity [count_pos n])
  have inf:Tendsto count atTop atTop:=tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have x:Tendsto z atTop (𝓝 0):=((tendsto_const_mul_atTop_of_pos (by norm_num:(0:ℝ)<2)).mpr inf).const_div_atTop v
  let q:=fun n=>Real.exp (-z n)
  have eq:Tendsto q atTop (𝓝 1):=by simpa only [q,Function.comp_def,neg_zero,Real.exp_zero] using (Real.continuous_exp.continuousAt.tendsto.comp x.neg)
  have den(n:ℕ):0<1-q n:=sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (pos n)))
  have filt(n:ℕ):1≤z n/(1-q n) ∧ z n/(1-q n)≤1+z n:=by
    have hp':0<q n:=Real.exp_pos _
    have b:=Real.add_one_le_exp (-z n)
    have t:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z n)) hp'.le
    have ee:q n*Real.exp (z n)=1:=by unfold q;rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
    rw [ee] at t
    exact ⟨(le_div_iff₀ (den n)).mpr (by change -z n+1≤q n at b;linarith), (div_le_iff₀ (den n)).mpr (by nlinarith only [t])⟩
  have r:Tendsto (fun n=>z n/(1-q n)) atTop (𝓝 1):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun n=>(filt n).1) (fun n=>(filt n).2)
    simpa using x.const_add 1
  have h:=(((eq.const_add 1).div_const 2).mul r).div_const v
  norm_num at h
  have L:=h.log (by positivity)
  rw [Real.log_inv] at L
  apply L.congr;intro n
  have nd:1-q n≠0:=(den n).ne'
  have T:0<4*((n:ℝ)+1):=by positivity
  have hq:0<1+q n:=by unfold q;positivity
  unfold timeQ centerTime
  rw [←Real.log_div (div_pos hq (den n)).ne' T.ne'];congr 1
  unfold z inlet count;field_simp [nd,hv.ne',(count_pos n).ne'];ring

def normalizedPhase (n:ℕ)(k:ℝ):ℂ:=
  ∫v in Ioi (0:ℝ),(Real.exp (-v):ℂ)*branch (timeQ n v-centerTime n) k

theorem gumbel_phase(k:ℝ):Tendsto (fun n=>normalizedPhase n k) atTop (𝓝 (Complex.Gamma (1-Complex.I*(k:ℂ)))):=by
  let μ:=volume.restrict (Ioi (0:ℝ))
  let F(n:ℕ)(v:ℝ):ℂ:=(Real.exp (-v):ℂ)*branch (timeQ n v-centerTime n) k
  let f(v:ℝ):ℂ:=(Real.exp (-v):ℂ)*branch (-Real.log v) k
  have sm(n:ℕ):AEStronglyMeasurable (F n) μ:=by apply Measurable.aestronglyMeasurable;unfold F timeQ inlet branch;fun_prop
  have bd(n:ℕ):∀ᵐ v ∂μ,‖F n v‖≤Real.exp (-v):=by
    apply Eventually.of_forall;intro v;unfold F;rw [norm_mul,LQG.Phenomenology.SolvableProb.unit_branch,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hl:∀ᵐ v ∂μ,Tendsto (fun n=>F n v) atTop (𝓝 (f v)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact ((show Continuous (fun t=>branch t k) by unfold branch;fun_prop).continuousAt.tendsto.comp (quantile_offset hv)).const_mul _
  have H:=tendsto_integral_of_dominated_convergence (fun v:ℝ=>Real.exp (-v)) sm (integrableOn_exp_neg_Ioi 0) bd hl
  have he:∫v,f v ∂μ=Complex.Gamma (1-Complex.I*(k:ℂ)):=by
    rw [Complex.Gamma_eq_integral (by simp),Complex.GammaIntegral];apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv;change 0<v at hv;dsimp only;unfold f branch
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne'),←Complex.ofReal_log hv.le]
    push_cast;congr 2;ring
  rw [he] at H;exact H

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.gumbel_phase
