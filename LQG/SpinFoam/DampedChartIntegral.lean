import LQG.SpinFoam.NonlinearSaddleZoom
import LQG.SpinFoam.FresnelDilation

/-! Real 44-dimensional chart integral with positive Gaussian damping.
A single change of real variables reproduces the true m²² Jacobian.
The weight may be any bounded measurable amplitude continuous at the saddle. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Filter Finset MeasureTheory Fresnel
open scoped BigOperators Topology Matrix
noncomputable section
abbrev Chart44:=Fin 44→ℝ
def squareMass(x:Chart44):ℝ:=∑i,(x i)^2
def window(δ:ℝ)(x:Chart44):ℝ:=Real.exp (-(δ/2)*squareMass x)
def localIntegral(f ρ:Chart44→ℂ)(m:ℕ)(δ:ℝ):ℂ:=∫x,f x^m*ρ x*↑(window (m*δ) x)
def zoomed(f ρ:Chart44→ℂ)(m:ℕ)(δ:ℝ)(x:Chart44):ℂ:=f (zoom m • x)^m*ρ (zoom m • x)*↑(window δ x)

theorem window_integrable{δ:ℝ}(pos:0<δ):Integrable (window δ):=by
  have f:window δ=fun x:Chart44=>∏i,Real.exp (-(δ/2)*(x i)^2):=by funext x;rw [window,squareMass,mul_sum,Real.exp_sum]
  rw [f];exact Integrable.fintype_prod (ι:=Fin 44) (μ:=fun _=>(volume:Measure ℝ)) (f:=fun _ (r:ℝ)=>Real.exp (-(δ/2)*r^2)) (fun _=>integrable_exp_neg_mul_sq (by linarith))
theorem squareMass_smul(r:ℝ)(x:Chart44):squareMass (r • x)=r^2*squareMass x:=by simp [squareMass,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum]
theorem zoom_window{m:ℕ}(hm:0 < m)(δ:ℝ)(x:Chart44):window (m*δ) (zoom m • x)=window δ x:=by
  have ne:(m:ℝ)≠0:=Nat.cast_ne_zero.mpr hm.ne'
  rw [window,window,squareMass_smul,zoom_square];congr 1;field_simp
theorem local_rescale(f ρ:Chart44→ℂ){m:ℕ}(hm:0 < m)(δ:ℝ):
   (m:ℂ)^22*localIntegral f ρ m δ=∫x,zoomed f ρ m δ x:=by
  let g:=fun x:Chart44=>f x^m*ρ x*↑(window (m*δ) x)
  have c(x:Chart44):g (zoom m • x)=zoomed f ρ m δ x:=by unfold g zoomed;rw [zoom_window hm]
  have pow:(zoom m)^44=((m:ℝ)⁻¹)^22:=by rw [←zoom_square,←pow_mul]
  have e:=Measure.integral_comp_smul_of_nonneg volume g (zoom m) (hR:=Real.sqrt_nonneg _)
  simp only [c,Module.finrank_pi,Fintype.card_fin,pow,←inv_pow,inv_inv,Complex.real_smul,ofReal_pow,ofReal_natCast] at e
  exact e.symm

theorem dominated_zoom{f ρ g:Chart44→ℂ}(fm:Measurable f)(rm:Measurable ρ)(rc:ContinuousAt ρ 0)
    (bound:∀x,‖f x‖≤1){C:ℝ}(ρb:∀x,‖ρ x‖≤C)(lim:∀x,Tendsto (fun m:ℕ=>f (zoom m • x)^m) atTop (𝓝 (g x))){δ:ℝ}(pos:0<δ):
    Tendsto (fun m:ℕ=>(m:ℂ)^22*localIntegral f ρ m δ) atTop (𝓝 (∫x,g x*ρ 0*↑(window δ x))):=by
  have hC:0≤C:=(norm_nonneg (ρ 0)).trans (ρb 0)
  have W:Continuous (window δ):=by unfold window squareMass;fun_prop
  have mz(m:ℕ):AEStronglyMeasurable (zoomed f ρ m δ):=by
    apply Measurable.aestronglyMeasurable;unfold zoomed;fun_prop
  have B(m:ℕ)(x:Chart44):‖zoomed f ρ m δ x‖≤C*window δ x:=by
    have wpos:0 ≤ window δ x:=(Real.exp_pos _).le
    rw [zoomed,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg wpos]
    apply mul_le_mul_of_nonneg_right _ wpos
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (n:=m) (norm_nonneg _) (bound _)) (norm_nonneg _)).trans (by simpa using ρb (zoom m • x))
  have point(x:Chart44):Tendsto (fun m=>zoomed f ρ m δ x) atTop (𝓝 (g x*ρ 0*↑(window δ x))):=by
    have t:Tendsto (fun m:ℕ=>zoom m • x) atTop (𝓝 0):=by simpa only [zero_smul] using zoom_limit.smul_const x
    exact ((lim x).mul (rc.tendsto.comp t)).mul_const _
  have L:=tendsto_integral_of_dominated_convergence (fun x:Chart44=>C*window δ x) mz ((window_integrable pos).const_mul C) (fun m=>ae_of_all _ (B m)) (ae_of_all _ point)
  apply L.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm;exact (local_rescale f ρ hm δ).symm
#print axioms local_rescale
#print axioms dominated_zoom
end
end LQG.SpinFoam.GroupHessian
