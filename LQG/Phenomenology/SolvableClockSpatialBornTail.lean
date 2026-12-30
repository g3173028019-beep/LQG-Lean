import LQG.Phenomenology.SolvableClockSpatialError

/-! # Sharp large-volume Born tail of a microscopic state at fixed scalar clock
For the actual single-orientation, unfiltered evolution of |N=1⟩,
  N log(4N)^6 P(N|s) → 64s²/π².
Here N=|ν|/(4λ)=n+1 on the parity-folded ε=0 solvable LQC lattice.
This is a *spatial* large-volume limit, not the fixed-detector long-time law.
The real part has an exponential volume cutoff; the leading imaginary part
does not. Positive density observables are unaffected by the fact that the
evolved state has no finite positive power moment of volume. -/
namespace LQG.Phenomenology.ClockReturn.Front
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.DensityVolume LQG.Phenomenology.DensityWeyl
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

theorem imag_spatial_future {s:ℝ}(hs:0≤s):
    Tendsto (fun n=>spatialScale n*(transition 0 n s).im) atTop (𝓝 (-8*s/π)):=by
  let U:=2*s+2
  have hU:s<U:=by unfold U;linarith
  have U1:1≤U:=by unfold U;linarith
  have hR:0<U+s:=by linarith
  have hgap:2*|s|≤U+s:=by rw [abs_of_nonneg hs];unfold U;linarith
  have hM:=(true_inverse_moment s hR hgap).comp (tendsto_add_atTop_nat 1)
  have E:=error_limit hs hU U1
  have H:=((E.sub (hM.const_mul (8*s))).div_const π)
  rw [mul_one,zero_sub,←neg_mul] at H
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply H.congr;intro n
  change (spatialScale (n+1)*windowError n s U-8*s*((siteWeight (n+1)/2)*centerTime (n+1)^3* _))/π=_
  have M:=match_amplitude n hs hU
  dsimp only [Function.comp_apply]
  rw [show windowError n s U=π*(transition 0 (n+1) s).im+4*s*(∫t in Ioi (U+s),responseSite (n+1) t*resolventTail s t) by linarith only [M]]
  unfold spatialScale;field_simp [Real.pi_ne_zero] <;> ring

theorem imag_spatial (s:ℝ):
    Tendsto (fun n=>spatialScale n*(transition 0 n s).im) atTop (𝓝 (-8*s/π)):=by
  rcases le_total 0 s with H|H
  · exact imag_spatial_future H
  · have T:=(imag_spatial_future (s:=-s) (by linarith)).neg
    rw [show -(-8*(-s)/π)= -8*s/π by ring] at T;apply T.congr;intro n
    rw [opposite_clock,Complex.conj_im];ring

private theorem real_bound (n:ℕ)(s:ℝ):
    |(transition 0 (n+1) s).re|≤8*(budget n)^2*|rapid s|^n:=by
  let y:=rapid s
  have hy:|y|<1:=by rw [show y=Real.tanh (s/2) from rapid_tanh _];exact Real.abs_tanh_lt_one _
  have yy:y^2≤1:=by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hy.le 2
  have h1:|1-y^2|≤2:=by rw [abs_le];constructor <;> linarith [sq_nonneg y]
  have w:siteWeight (n+1)≤budget n:=by apply (weight_le _).trans;unfold budget;push_cast;linarith
  have q:|y^((2*(n+1)))|≤|y|^n:=by rw [abs_pow];apply pow_le_pow_of_le_one (abs_nonneg _) hy.le;omega
  have v:|(2*((n+1:ℕ):ℝ)+1)-(2*((n+1:ℕ):ℝ)+3)*y^2|≤4*budget n:=by
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg y),abs_of_nonneg (show 0≤2*((n+1:ℕ):ℝ)+1 by positivity),abs_of_nonneg (show 0≤2*((n+1:ℕ):ℝ)+3 by positivity)]
    push_cast;unfold budget
    nlinarith [mul_nonneg (show 0≤2*((n:ℝ)+1)+3 by positivity) (sub_nonneg.mpr yy)]
  rw [cosine_all_volumes];simp only [abs_mul,abs_of_pos (LQG.Phenomenology.DensityWeyl.weight_pos (n+1))]
  calc _≤budget n*2*|y|^n*(4*budget n):=by gcongr <;> positivity [budget_one n]
       _=_:=by ring

theorem real_spatial (s:ℝ):Tendsto (fun n=>spatialScale n*(transition 0 n s).re) atTop (𝓝 0):=by
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h:|rapid s|<1:=by rw [rapid_tanh];exact Real.abs_tanh_lt_one _
  apply squeeze_zero (fun _=>norm_nonneg _) _ (show Tendsto (fun n=>512*(budget n^6*|rapid s|^n)) atTop (𝓝 0) by simpa using (polynomial_cutoff (abs_nonneg _) h 6).const_mul (512:ℝ))
  intro n
  change ‖spatialScale (n+1)*(transition 0 (n+1) s).re‖≤_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (scale_pos _)]
  calc _≤(64*budget n^4)*(8*budget n^2*|rapid s|^n):=mul_le_mul (scale_estimate n) (real_bound n s) (abs_nonneg _) (by positivity)
       _=_:=by ring

theorem bare_volume_born_tail (s:ℝ):
    Tendsto (fun n:ℕ=>((n:ℝ)+1)*centerTime n^6*‖transition 0 n s‖^2) atTop (𝓝 (64*s^2/π^2)):=by
  have H:=((real_spatial s).pow 2).add ((imag_spatial s).pow 2)
  rw [show (0:ℝ)^2+(-8*s/π)^2=64*s^2/π^2 by ring] at H
  apply H.congr;intro n
  rw [Complex.sq_norm,Complex.normSq_apply,mul_pow,mul_pow,spatialScale,mul_pow,real_weight_square];ring

end
end LQG.Phenomenology.ClockReturn.Front
#print axioms LQG.Phenomenology.ClockReturn.Front.imag_spatial
#print axioms LQG.Phenomenology.ClockReturn.Front.bare_volume_born_tail
