import LQG.SpinFoam.CoherentWave

/-! Relate the genuine CP¹ coherent wave to the affine L² principal series,
including its complex multiplier, and keep careful track of native chart
z=(1,u), Hermitian transport X† versus transpose chart (u,1) of the port. -/
namespace LQG.SpinFoam
open Complex Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem norm_phaseWeight_eq_cpow (p : ℝ) {c : ℂ} (hc : c≠0) :
    phaseWeight p (normSq c) = (↑(‖c‖):ℂ)^(2*I*(p:ℂ)-2) := by
  let a := ‖c‖
  have ha : 0<a := norm_pos_iff.mpr hc
  have hac : (a:ℂ)≠0 := by exact_mod_cast ha.ne'
  have hn : normSq c=a^2 := normSq_eq_norm_sq _
  rw [hn,phaseWeight,Real.log_pow]
  change _ = (a:ℂ)^(2*I*(p:ℂ)-2)
  rw [cpow_def_of_ne_zero hac,←Complex.ofReal_log ha.le,mul_sub,exp_sub]
  push_cast
  have ee : exp (↑(Real.log a)*2)=(a:ℂ)^2 := by
    rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_exp]
    norm_cast
    rw [show Real.log a*2=Real.log a+Real.log a by ring,Real.exp_add,Real.exp_log ha,sq]
  rw [ee]
  congr 2
  ring

theorem fraction_homogeneous {c : ℂ} (hc : c≠0) (xi z : Spinor) :
    spinFraction xi (scale c z) = (c/(↑‖c‖:ℂ))*spinFraction xi z := by
  unfold spinFraction
  rw [sizeSq_scale,Real.sqrt_mul (normSq_nonneg _),normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _),
    herm_scale_right,ofReal_mul,mul_div_mul_comm]

theorem wave_homogeneous (n : ℕ) (p : ℝ) (xi : Spinor) {z : Spinor} {c : ℂ}
    (hz : z≠(0,0)) (hc : c≠0) :
    cohWave n p xi (scale c z) = LightlikePort.mult (n:ℤ) p c * cohWave n p xi z := by
  rw [cohWave,sizeSq_scale,phaseWeight_cocycle _ (normSq_pos.mpr hc) (sizeSq_pos hz),
    norm_phaseWeight_eq_cpow p hc,fraction_homogeneous hc,mul_pow]
  simp only [LightlikePort.mult,cohWave,zpow_natCast]
  ring

/-- The chart change `u,1` ↔ `1,u` and switch between transpose and adjoint
turn X into S·conj(X)·S, S = [[0,1],[1,0]]. -/
def mirrorFrame (X : Frame) : Frame :=
  LightlikePort.SL2C.mk (conj (X.val 1 1)) (conj (X.val 1 0))
    (conj (X.val 0 1)) (conj (X.val 0 0)) (by
      have h := congrArg (starRingEnd ℂ) (LightlikePort.SL2C.det_eq X)
      simp only [map_sub,map_mul,map_one] at h
      linear_combination h)

theorem transported_chart_decomposition (X : Frame) (u : ℂ) (h : LightlikePort.den (mirrorFrame X) u≠0) :
    transport X (chart u) = scale (LightlikePort.den (mirrorFrame X) u)
      (chart (LightlikePort.mob (mirrorFrame X) u)) := by
  apply Prod.ext
  · simp [transport,chart,scale,LightlikePort.den,mirrorFrame,add_comm]
  · change _ = LightlikePort.den (mirrorFrame X) u * (LightlikePort.num (mirrorFrame X) u / _)
    rw [mul_div_cancel₀ _ h]
    simp [transport,LightlikePort.num,chart,mirrorFrame,add_comm]

theorem wave_action_ae (n : ℕ) (p : ℝ) (xi : Spinor) (X : Frame) :
    (fun u => cohWave n p xi (transport X (chart u))) =ᵐ[volume]
      LightlikePort.act (n:ℤ) p (mirrorFrame X) (fun u => cohWave n p xi (chart u)) := by
  filter_upwards [LightlikePort.ae_den_ne_zero (mirrorFrame X)] with u hu
  rw [transported_chart_decomposition X u hu,wave_homogeneous _ _ _ (chart_ne _) hu]
  rfl

#print axioms wave_homogeneous
#print axioms wave_action_ae
end
end LQG.SpinFoam
