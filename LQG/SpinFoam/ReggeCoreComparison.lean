import LQG.SpinFoam.ReggeDampedSymbol
import LQG.SpinFoam.DyadicCore
import LQG.SpinFoam.AngularHessianBlock

/-! On a bounded R/sqrt(m) central window the difference between the
actual bare and Abel-regulated kernels has normalized norm O_R(s),
uniform in the spin m. This is a bounded-domain estimate independently
of the separate uniform bounds for the moving intermediate shells. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Set Function MeasureTheory Filter KernelIBP
open scoped ContDiff Topology
noncomputable section
theorem lieWeight_pow(s:ℝ)(m:ℕ)(y:LieDomain):lieWeight (s,y)^m=lieWeight ((m:ℝ)*s,y):=by
  unfold lieWeight window;push_cast;rw [←Complex.exp_natCast_mul];congr 1;push_cast;ring
theorem lieWeight_zoom(s:ℝ)(m:ℕ)(hm:0 < m)(y:LieDomain):lieWeight (s,zoom m • y)^m=lieWeight (s,y):=by
  rw [lieWeight_pow];simp only [lieWeight,map_smul,zoom_window hm]
theorem lieWeight_error(s:ℝ)(sp : 0 ≤ s)(y:LieDomain):‖1-lieWeight (s,y)‖≤ s*(squareMass (linearRead y)/2):=by
  let u:=s*(squareMass (linearRead y)/2)
  have q:0 ≤ squareMass (linearRead y):=by unfold squareMass;positivity
  have up:0≤u:=by dsimp [u];positivity
  have factor:-(s/2)*squareMass (linearRead y)= -u:=by unfold u;ring
  have eq:1-lieWeight (s,y)=((1-Real.exp (-u):ℝ):ℂ):=by unfold lieWeight window;rw [factor];push_cast;rfl
  rw [eq,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  change 1-Real.exp (-u)≤u;linarith [Real.add_one_le_exp (-u)]
theorem zoom_integral(f:LieDomain→ℂ)(m:ℕ)(hm:0 < m):
    (m:ℂ)^22*∫x,f x = ∫y,f (zoom m • y):=by
  letI:=productVolume_haar
  have pow:(zoom m)^44=((m:ℝ)⁻¹)^22:=by rw [←zoom_square,←pow_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume f (zoom m) (hR:=Real.sqrt_nonneg _),block_dimensions.2.2,pow]
  simp only [←inv_pow,inv_inv,Complex.real_smul,ofReal_pow,ofReal_natCast]
variable (S:CriticalConfiguration)
attribute [local irreducible] relative action
theorem bounded_core(p:Face→ℝ)(B:CoreCut LieDomain)(A:LieDomain→ℂ)(a:ContDiff ℝ ∞ A)(ac:HasCompactSupport A)(R:ℝ)(rp:0<R):
    ∃C:ℝ,0≤C ∧ ∀s:ℝ,(0 ≤ s)→∀m:ℕ,(0 < m)→
      ‖(m:ℂ)^22*(B.core volume (S.relative p) A m (zoom m*R)-
       B.core volume (fun x=>S.dampKernel p (s,x)) A m (zoom m*R))‖≤ s*C:=by
  letI:=productVolume_haar
  obtain ⟨M,Mb⟩:=ac.exists_bound_of_continuousOn a.continuous.continuousOn
  let K:=max M 0
  have k0:0≤K:=le_max_right ..
  have ab(x:LieDomain):‖A x‖≤K:=by
    by_cases hx:x∈tsupport A
    · exact (Mb x hx).trans (le_max_left ..)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero];exact k0
  let ρ(y:LieDomain):=B.cut (R⁻¹ • y)
  let g(y:LieDomain):ℝ:=squareMass (linearRead y)/2*‖ρ y‖*K
  have rc:HasCompactSupport ρ:=B.compact.comp_smul (inv_ne_zero rp.ne')
  have cs:Continuous ρ:=B.smooth.continuous.comp (continuous_const_smul (R⁻¹:ℝ))
  have ms:Continuous (fun y:LieDomain=>squareMass (linearRead y)):=by unfold squareMass;fun_prop
  have gi:Integrable g:=(((ms.div_const 2).mul cs.norm).mul continuous_const).integrable_of_hasCompactSupport rc.norm.mul_left.mul_right
  have gp(y:LieDomain):0≤g y:=by
    have h:0 ≤ squareMass (linearRead y):=by unfold squareMass;positivity
    exact mul_nonneg (mul_nonneg (by linarith) (norm_nonneg _)) k0
  refine ⟨∫y,g y,integral_nonneg gp,?_⟩;intro s sp m hm
  let t:=zoom m*R;let w:=fun x:LieDomain=>B.cut (t⁻¹ • x)*A x
  have wc:HasCompactSupport w:=ac.mul_left
  have ws:Continuous w:=(B.smooth.continuous.comp (continuous_const_smul (t⁻¹:ℝ))).mul a.continuous
  have ii(F:LieDomain→ℂ)(fc:Continuous F):Integrable (fun x=>F x^m*w x):=((fc.pow m).mul ws).integrable_of_hasCompactSupport wc.mul_left
  let F:=fun x:LieDomain=>S.dampKernel p (s,x)
  have fc:Continuous F:=(S.dampKernel_smooth p).continuous.comp (continuous_const.prodMk continuous_id)
  have zm:0<zoom m:=Real.sqrt_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr hm))
  change ‖(m:ℂ)^22*((∫x,S.relative p x^m*w x)-(∫x,F x^m*w x))‖≤_
  rw [←integral_sub (ii _ (S.relative_smooth p).continuous) (ii F fc),zoom_integral _ m hm,←integral_const_mul]
  apply norm_integral_le_of_norm_le (gi.const_mul s)
  apply ae_of_all;intro y
  have sc:t⁻¹ • (zoom m • y)=R⁻¹ • y:=by rw [smul_smul,show t⁻¹*zoom m=R⁻¹ by dsimp [t];field_simp]
  have eq:S.relative p (zoom m • y)^m*w (zoom m • y)-F (zoom m • y)^m*w (zoom m • y)=
      S.relative p (zoom m • y)^m*(1-lieWeight (s,y))*ρ y*A (zoom m • y):=by
    dsimp only [F,dampKernel,w,ρ];rw [mul_pow,lieWeight_zoom s m hm,sc];ring
  rw [eq];simp only [norm_mul,norm_pow]
  have rBound : ‖S.relative p (zoom m • y)‖^m≤1:=pow_le_one₀ (norm_nonneg _) (S.relative_bounded p _)
  have q0:0 ≤ squareMass (linearRead y):=by unfold squareMass;positivity
  have inner:=mul_le_mul rBound (lieWeight_error s sp y) (norm_nonneg _) zero_le_one
  calc _≤1*(s*(squareMass (linearRead y)/2))*‖ρ y‖*K:=mul_le_mul (mul_le_mul_of_nonneg_right inner (norm_nonneg _)) (ab _) (norm_nonneg _) (by positivity)
       _=_:=by unfold g;ring
#print axioms bounded_core
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
