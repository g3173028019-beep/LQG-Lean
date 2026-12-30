import LQG.Phenomenology.QuantumDensityJointLocalization

/-! # The actual volume operator on finite moving packets
On a finite window, unlike the full Hilbert space, applying the
unbounded volume operator is legitimate. Divide it by the lowest
occupied physical volume, retaining rather than commuting its
fluctuations through the density observable. -/
namespace LQG.Phenomenology.DensityVolume
open LQG.Phenomenology.QuantumDensity
open Real Complex Filter Finset
open scoped Topology BigOperators InnerProductSpace ENNReal
noncomputable section

def center (L:ℕ):ℝ:=(L:ℝ)^2+3
def relWidth (L:ℕ):ℝ:=(L:ℝ)/center L
def primary (L:ℕ)(z:ℂ):Hilb:=boxState (L^2+1) L z
def volWeight (L j:ℕ):ℝ:=((j:ℝ)+1)/center L

theorem center_pos (L:ℕ):0<center L:=by unfold center;positivity
theorem width_nonneg (L:ℕ):0≤relWidth L:=by unfold relWidth;positivity [center_pos L]
theorem primary_outside {L j:ℕ}(z:ℂ)(h:j∉Finset.Ioc (L^2+1) (L^2+1+L+1)):primary L z j=0:=by
  change (windowScale L:ℂ)*boxWave _ _ z j=0;simp [box_at,h]

def raisedVolume (L:ℕ)(z:ℂ):Hilb:=
  let a:=fun j:ℕ=>(volWeight L j:ℂ)*primary L z j
  ⟨a,Memℓp.of_summable (by norm_num:0<(2:ℝ≥0∞).toReal) (hasSum_sum_of_ne_finset_zero
    (s:=Finset.Ioc (L^2+1) (L^2+1+L+1)) (fun j hj=>by simp [a,primary_outside z hj])).summable⟩

theorem raised_at (L j:ℕ)(z:ℂ):raisedVolume L z j=(volWeight L j:ℂ)*primary L z j:=rfl

theorem raised_difference (L:ℕ){z:ℂ}(hz:‖z‖=1):
    ‖raisedVolume L z-primary L z‖≤relWidth L:=by
  have hpop (j:ℕ):mag ((raisedVolume L z-primary L z) j)≤(relWidth L)^2*mag (primary L z j):=by
    change mag ((volWeight L j:ℂ)*primary L z j-primary L z j)≤_
    by_cases hm:j∈Finset.Ioc (L^2+1) (L^2+1+L+1)
    · have hw:|volWeight L j-1|≤relWidth L:=relative_support L j hm
      rw [show (volWeight L j:ℂ)*primary L z j-primary L z j=↑(volWeight L j-1)*primary L z j by push_cast;ring,mag_scale,←sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hw 2) (mag_nonneg _)
    · simp [primary_outside z hm,mag_zero]
  have hsum:=(hilb_summable (raisedVolume L z-primary L z)).tsum_le_tsum hpop ((hilb_summable (primary L z)).mul_left ((relWidth L)^2))
  rw [←hilb_norm,tsum_mul_left,←hilb_norm,show ‖primary L z‖=1 from box_unit hz _ _,one_pow,mul_one] at hsum
  exact (sq_le_sq₀ (norm_nonneg _) (width_nonneg L)).mp hsum

theorem actual_volume_near (z:ℂ)(hz:‖z‖=1):Tendsto (fun L:ℕ=>‖raisedVolume L z-primary L z‖) atTop (𝓝 0):=
  squeeze_zero (fun _=>norm_nonneg _) (fun _=>raised_difference _ hz) relative_window_vanishes

end
end LQG.Phenomenology.DensityVolume
#print axioms LQG.Phenomenology.DensityVolume.actual_volume_near
