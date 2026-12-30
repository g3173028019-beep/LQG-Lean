import LQG.Phenomenology.ThiemannRiggingShell
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Rigging the continuum of TR modes, without a delta/distribution product
Integrate against an arbitrary joint bounded continuous spectral test
on a compact gravitational k-band bounded away from the zero-energy edge.
The spatial transform of the selected Θ extension into dk is an input;
the scalar-frequency disintegration and its Jacobian are derived. -/
namespace LQG.Phenomenology.ThiemannRigging
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

theorem exact_width {ω t:ℝ} (hω:0<ω) (ht:0<t) (hz:t<ω^2) :
    hi ω t-lo ω t=2*t/(hi ω t+lo ω t) ∧ ω≤hi ω t+lo ω t :=by
  have H:0<hi ω t:=Real.sqrt_pos.mpr (by positivity)
  have L:0≤lo ω t:=Real.sqrt_nonneg _
  have A:(hi ω t)^2=ω^2+t:=Real.sq_sqrt (by positivity)
  have B:(lo ω t)^2=ω^2-t:=Real.sq_sqrt (sub_nonneg.mpr hz.le)
  have J:ω≤hi ω t:=by nlinarith [sq_abs ω]
  constructor
  · apply (eq_div_iff (by positivity : hi ω t+lo ω t≠0)).mpr;nlinarith
  · linarith

theorem bucket_norm {F:ℝ→ℂ} (hF:Continuous F) {M ω t:ℝ}
    (H:∀p,‖F p‖≤M) (hω:0<ω) (ht:0<t) (hz:t<ω^2) :
    ‖spectralBucket F ω t‖≤2*M/ω:=by
  obtain ⟨W,J⟩:=exact_width hω ht hz
  have m:0≤M:=(norm_nonneg _).trans (H 0)
  have pos:0<hi ω t+lo ω t:=lt_of_lt_of_le hω J
  have D:0≤hi ω t-lo ω t:=by rw [W];positivity
  have B:=intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=lo ω t) (b:=hi ω t) (C:=2*M) (f:=fun p=>F p+F (-p))
    (fun p _=>(norm_add_le _ _).trans (by linarith only [H p,H (-p)]))
  rw [abs_of_nonneg D,W] at B
  rw [spectralBucket,fold_window F hF,norm_smul,norm_smul]
  have e:‖(2:ℝ)⁻¹‖=1/2:=by norm_num
  rw [e,Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  calc
    1/2*(t⁻¹*_) ≤ 1/2*(t⁻¹*(2*M*(2*t/(hi ω t+lo ω t)))) :=by gcongr
    _ = 2*M/(hi ω t+lo ω t) :=by field_simp;ring
    _ ≤ _ :=div_le_div_of_nonneg_left (by positivity) hω J

theorem joint_bucket_continuous {F:ℝ→ℝ→ℂ} (hF:Continuous F.uncurry) (c t:ℝ) :
    Continuous (fun k=>spectralBucket (F k) (c*k) t):=by
  let g:=fun k p:ℝ=>F k p+F k (-p)
  have G:Continuous g.uncurry:=by
    change Continuous (fun q:ℝ×ℝ=>F q.1 q.2+F q.1 (-q.2))
    exact hF.add (hF.comp (continuous_fst.prodMk continuous_snd.neg))
  let P:=fun (k x:ℝ)=> ∫p in (0:ℝ)..x,g k p
  have C (v:ℝ→ℝ) (hv:Continuous v):Continuous (fun k=>P k (v k)):=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous G hv
  have A:Continuous (fun k=>hi (c*k) t):=by unfold hi;fun_prop
  have B:Continuous (fun k=>lo (c*k) t):=by unfold lo;fun_prop
  apply (continuous_const.smul (continuous_const.smul ((C _ A).sub (C _ B)))).congr
  intro k
  rw [spectralBucket,fold_window _ (hF.uncurry_left k)]
  congr 2
  exact intervalIntegral.integral_interval_sub_left
    ((G.uncurry_left k).intervalIntegrable _ _) ((G.uncurry_left k).intervalIntegrable _ _)

/-- 0<a≤k≤b, ω=ck (put c=√(12πG)). The test includes complex
off-diagonal matrix elements of pairs of kinematic spectral packets. -/
theorem rigging_band {F:ℝ→ℝ→ℂ} (hF:Continuous F.uncurry) {M c a b:ℝ}
    (hc:0<c) (ha:0<a) (H:∀k∈Icc a b,∀p,‖F k p‖≤M):
    Tendsto (fun t:ℝ=> ∫k in Icc a b,spectralBucket (F k) (c*k) t)
      (𝓝[>] 0) (𝓝 (∫k in Icc a b,(2*(c*k))⁻¹ • (F k (c*k)+F k (-(c*k))))) :=by
  apply tendsto_integral_filter_of_dominated_convergence (fun _:ℝ=>2*M/(c*a))
  · exact .of_forall fun t=>(joint_bucket_continuous hF c t).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show 0<(c*a)^2 by positivity)).filter_mono nhdsWithin_le_nhds] with t ht hz
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with k hk
    have hca:0<c*a:=by positivity
    have A:c*a≤c*k:=mul_le_mul_of_nonneg_left hk.1 hc.le
    have J:=bucket_norm (hF.uncurry_left k) (H k hk) (hca.trans_le A) ht
      (hz.trans_le (pow_le_pow_left₀ hca.le A 2))
    exact J.trans (div_le_div_of_nonneg_left (by nlinarith only [(norm_nonneg _).trans (H k hk 0)]) hca A)
  · exact continuous_const.integrableOn_Icc
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with k hk
    exact positive_energy_rigging _ (hF.uncurry_left k) (mul_pos hc (ha.trans_le hk.1))

end
end LQG.Phenomenology.ThiemannRigging
#print axioms LQG.Phenomenology.ThiemannRigging.rigging_band
