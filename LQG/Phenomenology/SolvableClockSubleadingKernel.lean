import LQG.Phenomenology.SolvableClockWeightedFront
import LQG.Phenomenology.SolvableClockSpatialBornTail

/-! # The subleading kernel that survives a coherent clock-pulse cancellation
The cubic front is common to all scalar times. Subtract it *before* taking a
large-volume limit; the remaining normalized physical front has the finite
coefficient 2s². The positive cutoff is common to all interfering amplitudes. -/
namespace LQG.Phenomenology.ClockReturn.Front
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.DensityWeyl
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def kernelShape(s t:ℝ):ℝ:=s^2*(2-(s/t)^2)/(1-(s/t)^2)^2

theorem shape_bound {s t:ℝ}(ht:0<t)(hs:2*|s|≤t):‖kernelShape s t‖≤8*s^2:=by
  have hv:|s/t|≤1/2:=by rw [abs_div,abs_of_pos ht,div_le_div_iff₀ ht (by norm_num)];linarith
  have hv2:(s/t)^2≤(1/2:ℝ)^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hv 2
  have hhalf:1/2≤1-(s/t)^2:=by linarith
  have hd: (1/2:ℝ)^2 ≤ (1-(s/t)^2)^2:=pow_le_pow_left₀ (by norm_num) hhalf 2
  unfold kernelShape;rw [Real.norm_of_nonneg (by positivity [show 0≤2-(s/t)^2 by linarith]),div_le_iff₀ (sq_pos_of_pos (by linarith))]
  nlinarith only [mul_nonneg (sq_nonneg s) (sq_nonneg (s/t)),mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hd)]

theorem kernel_decomp {t s:ℝ}(ht:0<t)(hs:2*|s|≤t):
    resolventTail s t=1/t^3+kernelShape s t/t^5:=by
  have hb:|s|<t:=by linarith [abs_nonneg s]
  have h2:0<t^2-s^2:=sub_pos.mpr (by simpa only [sq_abs] using pow_lt_pow_left₀ hb (abs_nonneg s) (by norm_num : (2:ℕ)≠0))
  have ht2:t^2≠0:=pow_ne_zero 2 ht.ne'
  unfold resolventTail kernelShape
  rw [div_pow,show 1-s^2/t^2=(t^2-s^2)/t^2 by field_simp]
  field_simp [ht.ne',h2.ne'];ring

private theorem weight_integrable (n d:ℕ)(hd:1<d){g:ℝ→ℝ}{R K:ℝ}(hR:0<R)(gm:Measurable g)(gb:∀t,R≤t→‖g t‖≤K):
    IntegrableOn (fun t=>responseSite n t*(g t/t^d)) (Ioi R):=by
  have hi:IntegrableOn (fun t:ℝ=>(t^d)⁻¹) (Ioi R):=by
    apply (integrableOn_Ioi_rpow_of_lt (a:=-((d:ℕ):ℝ)) (neg_lt_neg (show (1:ℝ)<d by exact_mod_cast hd)) hR).congr_fun _ measurableSet_Ioi
    intro t ht;dsimp only;rw [Real.rpow_neg (hR.trans ht).le,Real.rpow_natCast]
  apply (hi.const_mul (4*siteWeight n*K)).mono' (by apply Measurable.aestronglyMeasurable;exact ((impulse_cont n).measurable.mul (gm.div (measurable_id.pow_const d))))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp:0<t:=hR.trans ht
  have h:|rapid t|≤1:=by rw [rapid_tanh];exact (Real.abs_tanh_lt_one _).le
  have hr:‖responseSite n t‖≤4*siteWeight n:=by simpa using impulse_bound (n:=0) h (le_refl _) (Nat.zero_le n)
  simp only [norm_mul,norm_div,Real.norm_of_nonneg (pow_nonneg hp.le d)]
  have HH:=mul_le_mul hr (gb t ht.le) (norm_nonneg _) (by positivity [LQG.Phenomenology.DensityWeyl.weight_pos n])
  simpa only [div_eq_mul_inv,←mul_assoc] using mul_le_mul_of_nonneg_right HH (inv_nonneg.mpr (pow_nonneg hp.le d))

def cubicFront(n:ℕ)(R:ℝ):ℝ:=∫t in Ioi R,responseSite n t*(1/t^3)

theorem difference_front (s:ℝ){R:ℝ}(hR:0<R)(hgap:2*|s|≤R):
    Tendsto (fun n=>(siteWeight n/2)*centerTime n^5*((∫t in Ioi R,responseSite n t*resolventTail s t)-cubicFront n R)) atTop (𝓝 (2*s^2)):=by
  have gm:Measurable (kernelShape s):=by unfold kernelShape;fun_prop
  have gb(t:ℝ)(ht:R≤t):‖kernelShape s t‖≤8*s^2:=shape_bound (hR.trans_le ht) (hgap.trans ht)
  have h0:Tendsto (fun t:ℝ=>(s/t)^2) atTop (𝓝 (0:ℝ)):=by simpa using ((tendsto_id (α:=ℝ)).const_div_atTop s).pow 2
  have hl:Tendsto (kernelShape s) atTop (𝓝 (2*s^2)):=by
    have H:=(((tendsto_const_nhds (x:=(2:ℝ))).sub h0).const_mul (s^2)).div (((tendsto_const_nhds (x:=(1:ℝ))).sub h0).pow 2) (by norm_num)
    change Tendsto (fun t=>s^2*(2-(s/t)^2)/(1-(s/t)^2)^2) _ _
    convert H using 1 <;> first | rfl | norm_num <;> ring
  have L:=inverse_front 5 hR (by positivity) gm gb hl
  apply L.congr;intro n;congr 1
  have hi:=weight_integrable n 5 (by decide) hR gm gb
  have hc:=weight_integrable n 3 (by decide) (g:=fun _=>1) (K:=1) hR measurable_const (fun _ _=>by norm_num)
  unfold cubicFront;apply eq_sub_of_add_eq
  rw [←integral_add hi hc];apply setIntegral_congr_fun measurableSet_Ioi;intro t ht
  dsimp only;rw [kernel_decomp (hR.trans ht) (hgap.trans ht.le)];ring

end
end LQG.Phenomenology.ClockReturn.Front
#print axioms LQG.Phenomenology.ClockReturn.Front.difference_front
