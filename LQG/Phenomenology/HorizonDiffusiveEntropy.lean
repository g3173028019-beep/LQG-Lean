import LQG.Phenomenology.HorizonDiffusiveCrossover
import LQG.Phenomenology.HorizonLogCorrection

/-! # Actual entropy crossover, compared with the ordinary SU(2) vacuum
In the half-spin packet the level-dependent heat profile changes the
constant accompanying the logarithmic entropy correction. Its ratio to
the ordinary Catalan dimension is a strictly positive fraction at any
finite nonzero diffusive aspect ratio. No all-label correction is assumed.
-/
namespace LQG.Phenomenology.Horizon.Diffusion
open LQG.Phenomenology.Horizon Real Filter
open scoped Topology BigOperators
noncomputable section

theorem profile_pos {τ:ℝ} (hτ:0<τ) : 0<profile τ:=by
  have hs : Summable (fun j : ℕ=>alpha j^2*exp (-τ*alpha j^2)):=by
    apply (tail_summable hτ).of_nonneg_of_le (fun _=>by positivity)
    intro j
    unfold tail
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [←exp_natCast_mul,exp_le_exp]
    have hJ: (0:ℝ)≤j:=by positivity
    have hp: (2:ℝ)≤π^2:=by nlinarith [two_le_pi,sq_nonneg (π-1)]
    have hd : 2*(j:ℝ)≤alpha j^2:=by
      unfold alpha;rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg ((j:ℝ)+1)),sq_nonneg (j:ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left hd hτ.le]
  exact mul_pos (by norm_num) (hs.tsum_pos (fun _=>by positivity) 0 (by positivity [alpha_pos 0]))

def diffusivePrefactor (τ:ℝ):=profile τ*(τ*sqrt τ)

theorem diffusive_normalization {k:ℕ→ℕ} (hk:Tendsto k atTop atTop) {τ:ℝ} (hτ:0<τ)
    (hr:Tendsto (fun n:ℕ=>(n:ℝ)/(size (k n))^2) atTop (𝓝 τ)) :
    Tendsto (normalizedHalf k) atTop (𝓝 (diffusivePrefactor τ)):=by
  have hh:= (diffusive_horizon_count hk hτ (n:=id) hr).mul (hr.mul hr.sqrt)
  apply hh.congr
  intro n
  simp only [id_eq,normalizedHalf,Real.sqrt_div (Nat.cast_nonneg _),Real.sqrt_sq (size_pos _).le]
  field_simp [(size_pos _).ne']

theorem diffusive_entropy {k:ℕ→ℕ} (hk:Tendsto k atTop atTop) {τ:ℝ} (hτ:0<τ)
    (hr:Tendsto (fun n:ℕ=>(n:ℝ)/(size (k n))^2) atTop (𝓝 τ)) :
    Tendsto (fun n:ℕ=>log (channels (k n) (2*n) 0:ℝ)-(n:ℝ)*log 4+(3/2:ℝ)*log (n:ℝ))
       atTop (𝓝 (log (diffusivePrefactor τ))):=by
  have hP: 0<diffusivePrefactor τ:=mul_pos (profile_pos hτ) (mul_pos hτ (sqrt_pos.mpr hτ))
  apply ((diffusive_normalization hk hτ hr).log hP.ne').congr'
  filter_upwards [hk.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with n hkn hn
  have hp:=cutoff_monotone (2*n) 0 hkn
  rw [k_one_vacuum] at hp
  have hc:0<(channels (k n) (2*n) 0:ℝ):=by exact_mod_cast (show 0<channels (k n) (2*n) 0 by omega)
  have hN:0<(n:ℝ):=by exact_mod_cast hn
  unfold normalizedHalf
  rw [log_div (by positivity) (by positivity),log_mul (mul_ne_zero hc.ne' hN.ne') (sqrt_pos.mpr hN).ne',
    log_mul hc.ne' hN.ne',log_pow,log_sqrt hN.le];ring

theorem cutoff_to_ordinary {k:ℕ→ℕ} (hk:Tendsto k atTop atTop) {τ:ℝ} (hτ:0<τ)
    (hr:Tendsto (fun n:ℕ=>(n:ℝ)/(size (k n))^2) atTop (𝓝 τ)) :
    Tendsto (fun n:ℕ=>(channels (k n) (2*n) 0:ℝ)/(catalan n:ℝ)) atTop
      (𝓝 (sqrt π * diffusivePrefactor τ)):=by
  have hC:=normalized_half_limit id (Filter.Eventually.of_forall (fun _=>le_rfl))
  have hh:=(diffusive_normalization hk hτ hr).div hC (show 1/sqrt π≠0 by positivity [pi_pos])
  rw [show diffusivePrefactor τ/(1/sqrt π)=sqrt π*diffusivePrefactor τ by rw [div_div_eq_mul_div,div_one,mul_comm]] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change normalizedHalf k n / normalizedHalf id n=_
  simp only [normalizedHalf,id_eq,growing_level_catalan (le_refl n)]
  have hn':0<(n:ℝ):=by exact_mod_cast hn
  field_simp [hn'.ne',(sqrt_pos.mpr hn').ne']

end
end LQG.Phenomenology.Horizon.Diffusion

#print axioms LQG.Phenomenology.Horizon.Diffusion.diffusive_entropy
#print axioms LQG.Phenomenology.Horizon.Diffusion.cutoff_to_ordinary
