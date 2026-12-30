import LQG.Phenomenology.ThiemannVisibilityDisk
import LQG.Phenomenology.ThiemannVolumePreparedBand

/-! # The sharp high-pass contrast for the physical matched dk packets

This file specializes the checked ordered-field disk to the existing
TR mode matching and positive-frequency L² measure. A null set of modes
is immaterial. The observable is the complement of the projection onto
the incident spectral ray, not an individual volume-site measurement.
-/
namespace LQG.Phenomenology.ThiemannQuantum
open MeasureTheory Filter Set Complex TRVisibility
open scoped ComplexConjugate
noncomputable section

def complexPhase (u t : ℝ) : ℂ := ⟨phR u t, phI u t⟩
def arcCenter (u a b : ℝ) : ℂ := ⟨midR u a b, midI u a b⟩

private theorem phase_coords (u : ℝ) {t : ℝ} (T : 0<t) :
    (⟨u,t⟩:ℂ)/conj (⟨u,t⟩:ℂ)=complexPhase u t := by
  have n : (⟨u,t⟩:ℂ)≠0 := by
    intro h
    have h' := congrArg Complex.im h
    change t=0 at h'
    exact T.ne' h'
  have D : d u t≠0 := (d_pos u T).ne'
  apply (div_eq_iff (show conj (⟨u,t⟩:ℂ)≠0 by simpa using n)).2
  apply Complex.ext <;>
    simp [complexPhase,Complex.mul_re,Complex.mul_im,phR,phI] <;>
    field_simp [D] <;> unfold d <;> ring

theorem matched_complex_phase {k:ℝ}(hk:0<k)(β:ℝ)(s:Real.sin β≠0):
    multiplier β k=complexPhase (Real.cos β/Real.sin β) (barrier k):=by
  let u:=Real.cos β/Real.sin β
  let z:ℂ:=⟨u,barrier k⟩
  have w:modeAmp (Real.cos β) (Real.sin β) k=(Real.sin β:ℂ)*z:=by
    apply Complex.ext <;> simp [modeAmp,z,u,Complex.mul_re,Complex.mul_im] <;>
      field_simp [s]
  rw [multiplier,←reflection_formula hk,reflectPhase,w,map_mul,conj_ofReal,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr s)]
  exact phase_coords _ (bar_pos hk)

private theorem disk_norm (u:ℝ){a b t:ℝ}(A:0<a)(h:a≤t)(j:t≤b):
    ‖complexPhase u t-arcCenter u a b‖≤(b-a)/(a+b):=by
  have ab:=h.trans j
  have sp:0<a+b:=by linarith
  apply (le_div_iff₀ sp).2
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) sp.le) (sub_nonneg.mpr ab)).1
  rw [mul_pow,Complex.sq_norm,Complex.normSq_apply]
  have H:=band_disk u A h j
  dsimp only at H
  change ((phR u t-midR u a b)*(phR u t-midR u a b)+
    (phI u t-midI u a b)*(phI u t-midI u a b))*(a+b)^2 ≤ (b-a)^2
  nlinarith only [H]

private theorem horizontal_reflection (β:ℝ)(hs:Real.sin β=0)(f:Packet):
    reflected β f=f:=by
  apply Lp.ext
  filter_upwards [reflected_ae β f,ae_restrict_mem (μ:=volume) measurableSet_Ioi] with k h hk
  rw [h]
  have z : modeAmp (Real.cos β) (Real.sin β) k=(Real.cos β:ℂ):=by
    apply Complex.ext <;> simp [modeAmp,hs]
  have nz: (Real.cos β:ℂ)≠0 := z ▸ amp_ne_zero hk β
  rw [multiplier,←reflection_formula hk,reflectPhase,z,conj_ofReal,div_self nz,one_mul]

/-- A general center need not be unit. Optimizing the scalar center cannot
do better than the orthogonal projection onto the unit input ray. -/
theorem return_ray_variance (f v:Packet)(F:‖f‖=1)(V:‖v‖=1)(z:ℂ):
    1-‖Inner.inner ℂ f v‖^2≤‖v-z • f‖^2:=by
  have h:=Complex.re_le_norm (Inner.inner ℂ v (z • f))
  rw [inner_smul_right,norm_mul,norm_inner_symm v f] at h
  rw [norm_sub_sq (𝕜:=ℂ),norm_smul,F,V,mul_one]
  change 1-‖Inner.inner ℂ f v‖^2≤(1:ℝ)^2-2*(Inner.inner ℂ v (z • f)).re+‖z‖^2
  nlinarith [sq_nonneg (‖Inner.inner ℂ f v‖-‖z‖)]

theorem sharp_return_band (β:ℝ)(f:Packet)(F:‖f‖=1){a b:ℝ}(A:0<a)(AB:a≤b)
    (window:∀ᵐ k ∂momMeasure,f k≠0→a≤barrier k ∧ barrier k≤b):
    1-‖Inner.inner ℂ f (reflected β f)‖^2≤((b-a)/(a+b))^2:=by
  have V:‖reflected β f‖=1:=(packet_norm β f).trans F
  by_cases hs:Real.sin β=0
  · have H:=return_ray_variance f (reflected β f) F V 1
    rw [horizontal_reflection β hs f] at H ⊢
    simp only [one_smul,sub_self,norm_zero,zero_pow (by decide : 2≠0)] at H
    exact H.trans (sq_nonneg _)
  let u:=Real.cos β/Real.sin β
  let z:=arcCenter u a b
  let R:=(b-a)/(a+b)
  have n:‖reflected β f-z • f‖≤R*‖f‖:=by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [window,ae_restrict_mem (μ:=volume) measurableSet_Ioi,reflected_ae β f,
      Lp.coeFn_sub (reflected β f) (z • f),Lp.coeFn_smul z f] with k h hk w d₁ d₂
    rw [d₁,Pi.sub_apply,w,d₂,Pi.smul_apply,smul_eq_mul,←sub_mul,norm_mul]
    by_cases e:f k=0
    · simp [e]
    rw [matched_complex_phase hk β hs]
    exact mul_le_mul_of_nonneg_right (disk_norm u A (h e).1 (h e).2) (norm_nonneg _)
  rw [F,mul_one] at n
  exact (return_ray_variance f _ F V z).trans (pow_le_pow_left₀ (norm_nonneg _) n 2)

private theorem barrier_monotone : Monotone barrier:=by
  intro x y e
  have q:qMode y≤qMode x:=Real.exp_le_exp.2 (by
    dsimp [qMode]
    nlinarith [mul_le_mul_of_nonneg_left e Real.pi_pos.le])
  rw [barrier_eq,barrier_eq]
  apply (div_le_div_iff₀ (by dsimp [qMode];positivity) (by dsimp [qMode];positivity)).2
  nlinarith only [q]

theorem sharp_highpass {K:ℝ}(P:0<K)(β:ℝ)(f:Packet)(F:‖f‖=1)
    (support:∀ᵐ k ∂momMeasure,k<K→f k=0):
    1-‖Inner.inner ℂ f (reflected β f)‖^2≤(qMode K)^2:=by
  let a:=barrier K
  have A:0<a:=bar_pos P
  have J:a≤1:=(Real.tanh_lt_one _).le
  have h:=sharp_return_band β f F A J (by
    filter_upwards [support] with k supp nf
    exact ⟨barrier_monotone (le_of_not_gt (fun lt=>nf (supp lt))),(Real.tanh_lt_one _).le⟩)
  have c:(1-a)*(1-a)=qMode K*qMode K*((1+a)*(1+a)):=by
    dsimp [a];rw [barrier_eq];exact high_pass_factor (Real.exp_pos _).le
  have t:((1-a)/(a+1))^2=(qMode K)^2:=by
    rw [div_pow];apply (div_eq_iff (pow_ne_zero _ (show a+1≠0 by linarith))).2
    nlinarith only [c]
  exact h.trans_eq t

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.sharp_highpass
