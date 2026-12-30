import LQG.Phenomenology.SolvableClockFrontMatching

/-! # Exponentially small absolute remainder at fixed scalar time
The constants are uniform in the measured destination volume, not in the
chosen scalar time. The logarithmic normalization cannot enlarge these errors. -/
namespace LQG.Phenomenology.ClockReturn.Front
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.DensityWeyl
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

theorem budget_one (n:ℕ):1≤budget n:=by unfold budget;linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem response_band (n:ℕ){s U t:ℝ}(ht:|t|≤U+s):
    |responseSite (n+1) t|≤4*(budget n)^4*(rapid (U+s))^n:=by
  have w:siteWeight (n+1)≤budget n:=by apply (weight_le _).trans;unfold budget;push_cast;linarith
  have h1:=budget_one n
  have hb:budget n≤(budget n)^4:=by simpa using pow_le_pow_right₀ h1 (show 1≤4 by decide)
  have r0:0≤rapid (U+s):=(abs_nonneg _).trans (rapid_window ht)
  exact (impulse_bound (rapid_window ht) (below_one _).le (by omega : n≤n+1)).trans (by gcongr;exact w.trans hb)

theorem error_estimate (n:ℕ){s U:ℝ}(hs:0≤s)(hU:s<U)(U1:1≤U):
    |windowError n s U|≤(32*U+8+8*s)*(budget n)^4*(rapid (U+s))^n:=by
  have h0:=hs.trans_lt hU
  let Q:ℝ:=(budget n)^4*(rapid (U+s))^n
  have rq:0<rapid (U+s):=rapid_pos (by linarith)
  have q0:0≤Q:=by dsimp [Q];positivity
  have near:=near_integral n hs h0
  rw [add_comm s U] at near
  have mid:|2*responseSite (n+1) s/U|≤8*Q:=by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos h0,div_le_iff₀ h0]
    have H:=response_band (U:=U) (s:=s) n (t:=s) (by rw [abs_of_nonneg hs];linarith)
    change _≤4*budget n^4*rapid (U+s)^n at H
    nlinarith only [H,mul_nonneg q0 (sub_nonneg.mpr U1), show Q=budget n^4*rapid (U+s)^n from rfl]
  have lo:U-s≤U+s:=by linarith
  have outer:|∫t in Ioc (U-s) (U+s),sheet (n+1) (-s) t|≤8*s*Q:=by
    have H:=norm_setIntegral_le_of_norm_le_const (μ:=volume) (f:=sheet (n+1) (-s)) (s:=Ioc (U-s) (U+s)) measure_Ioc_lt_top
      (C:=4*Q) (fun t ht=>by
        rcases ht with ⟨ha,hb⟩
        have hden:1≤t+s:=by linarith
        have he:1≤(t+s)^2:=by nlinarith [mul_nonneg (show 0≤t+s-1 by linarith) (show 0≤t+s+1 by linarith)]
        have hp:0<(t+s)^2:=by linarith
        rw [Real.norm_eq_abs,sheet,sub_neg_eq_add,abs_div,abs_of_pos hp,div_le_iff₀ hp]
        apply (response_band (U:=U) (s:=s) n (t:=t) (by rw [abs_of_nonneg (by linarith :0≤t)];exact hb)).trans
        change 4*budget n^4*rapid (U+s)^n≤4*Q*(t+s)^2
        nlinarith only [mul_nonneg q0 (sub_nonneg.mpr he),show Q=budget n^4*rapid (U+s)^n from rfl])
    rw [Real.norm_eq_abs,Real.volume_real_Ioc_of_le lo] at H;nlinarith only [H]
  unfold windowError
  apply (abs_add_le ..).trans;apply (add_le_add (abs_add_le ..) (le_refl _)).trans
  unfold Q at mid outer
  linarith only [near,mid,outer]

def spatialScale(n:ℕ):ℝ:=siteWeight n*centerTime n^3

theorem scale_pos(n:ℕ):0<spatialScale n:=by unfold spatialScale;positivity [LQG.Phenomenology.DensityWeyl.weight_pos n,center_positive n]

theorem polynomial_cutoff {r:ℝ}(r0:0≤r)(r1:r<1)(d:ℕ):
    Tendsto (fun n=>(budget n)^d*r^n) atTop (𝓝 0):=by
  have H:=tendsto_pow_const_mul_const_pow_of_lt_one d r0 r1
  apply squeeze_zero' (.of_forall fun n=>by unfold budget;positivity) _ (show Tendsto (fun n:ℕ=>2^d*((n:ℝ)^d*r^n)) atTop (𝓝 0) by simpa using H.const_mul ((2:ℝ)^d))
  filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
  have hc:(3:ℝ)≤n:=by exact_mod_cast hn
  rw [←mul_assoc,←mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by unfold budget;positivity);unfold budget;linarith

theorem scale_estimate (n:ℕ):spatialScale (n+1)≤64*(budget n)^4:=by
  have w:siteWeight (n+1)≤budget n:=by apply (weight_le _).trans;unfold budget;push_cast;linarith
  have C:centerTime (n+1)≤4*budget n:=by unfold centerTime;apply (Real.log_le_sub_one_of_pos (by positivity)).trans;unfold budget;push_cast;linarith
  unfold spatialScale
  calc _≤budget n*(4*budget n)^3:=by gcongr <;> positivity [center_positive (n+1),LQG.Phenomenology.DensityWeyl.weight_pos (n+1),budget_one n]
       _=_:=by ring

theorem error_limit {s U:ℝ}(hs:0≤s)(hU:s<U)(U1:1≤U):
    Tendsto (fun n=>spatialScale (n+1)*windowError n s U) atTop (𝓝 0):=by
  let r:=rapid (U+s);let K:=32*U+8+8*s
  have r0:0<r:=rapid_pos (by linarith)
  have k0:0≤K:=by unfold K;linarith
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _=>norm_nonneg _) _ (show Tendsto (fun n=>(64*K)*(budget n^8*r^n)) atTop (𝓝 0) by simpa using (polynomial_cutoff r0.le (below_one _) 8).const_mul (64*K))
  intro n;rw [Real.norm_eq_abs,abs_mul,abs_of_pos (scale_pos _)]
  calc _≤(64*budget n^4)*(K*budget n^4*r^n):=mul_le_mul (scale_estimate n) (error_estimate n hs hU U1) (abs_nonneg _) (by positivity)
       _=_:=by ring

end
end LQG.Phenomenology.ClockReturn.Front
#print axioms LQG.Phenomenology.ClockReturn.Front.error_limit
