import LQG.Phenomenology.ThiemannQuantumScattering

/-! # Uniform and optimal high-momentum suppression of extension shape
The constant projective phase is not a distinct packet ray. The remaining
energy dependence is real, but bounded by 2 exp(-πk), uniformly even as
the extension tends to the vertical one. The coefficient 2 is sharp. -/
namespace LQG.Phenomenology.ThiemannQuantum
open Complex
open scoped ComplexConjugate
noncomputable section

theorem circle_eq {r:ℂ}(hr:‖r‖=1):r.re^2+r.im^2=1:=by
  simpa [Complex.normSq_apply,←sq,hr] using (Complex.sq_norm r).symm

theorem perpendicular_chord {r:ℂ}(hr:‖r‖=1):‖1-r^2‖=2*|r.im|:=by
  have e:r*conj r=1:=by rw [Complex.mul_conj',hr];norm_num
  have z:conj r-r=((-2*r.im:ℝ):ℂ)*I:=by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  rw [show 1-r^2=r*(conj r-r) by rw [mul_sub,e];ring,norm_mul,hr,one_mul,z,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  norm_num

theorem denominator_excess (q:ℝ){r:ℂ}(hr:‖r‖=1):
    ‖1+(q:ℂ)*r‖^2-r.im^2=(r.re+q)^2:=by
  rw [Complex.sq_norm,Complex.normSq_apply];simp [Complex.mul_re,Complex.mul_im]
  linear_combination (q^2-1)*circle_eq hr

theorem mob_distance_eq {q:ℝ}{r:ℂ}(hq:0≤q)(h1:q<1)(hr:‖r‖=1):
    ‖mob q r-r‖=2*q*|r.im|/‖1+(q:ℂ)*r‖:=by
  have d:=mob_den hq h1 hr
  rw [show mob q r-r=q*(1-r^2)/(1+q*r) by rw [mob,div_sub' d];congr 1;ring,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hq,perpendicular_chord hr]
  ring

theorem sharp_bound {q:ℝ}{r:ℂ}(hq:0≤q)(h1:q<1)(hr:‖r‖=1):‖mob q r-r‖≤2*q:=by
  have d:=norm_pos_iff.mpr (mob_den hq h1 hr)
  have e:=denominator_excess q hr
  have b:|r.im|≤‖1+(q:ℂ)*r‖:=by nlinarith [sq_abs r.im,sq_nonneg (r.re+q),abs_nonneg r.im]
  rw [mob_distance_eq hq h1 hr];apply (div_le_iff₀ d).mpr
  exact mul_le_mul_of_nonneg_left b (by positivity)

theorem equality_iff {q:ℝ}{r:ℂ}(hq:0<q)(h1:q<1)(hr:‖r‖=1):
    ‖mob q r-r‖=2*q ↔ r.re= -q:=by
  have d:=norm_pos_iff.mpr (mob_den hq.le h1 hr)
  have e:=denominator_excess q hr
  rw [mob_distance_eq hq.le h1 hr,div_eq_iff d.ne',mul_right_inj' (show (2*q:ℝ)≠0 by positivity)]
  constructor
  · intro h;rw [←h,sq_abs] at e;nlinarith [sq_nonneg (r.re+q)]
  · intro h;rw [h] at e;nlinarith [sq_abs r.im,abs_nonneg r.im]

theorem sharp_attained {q:ℝ}(hq:0<q)(h1:q<1):∃ r:ℂ,‖r‖=1 ∧ ‖mob q r-r‖=2*q:=by
  let r:ℂ:=⟨-q,Real.sqrt (1-q^2)⟩
  have h:0≤1-q^2:=by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr h1.le),sq_nonneg (1-q)]
  have u:‖r‖=1:=by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    change (-q)*(-q)+Real.sqrt (1-q^2)*Real.sqrt (1-q^2)=1^2
    nlinarith [Real.sq_sqrt h]
  exact ⟨r,u,(equality_iff hq h1 u).mpr rfl⟩

theorem extension_bound {k:ℝ}(hk:0<k)(b:ℝ):‖reflectPhase b k-highPhase b‖≤2*qMode k:=by
  rw [reflection_formula hk];exact sharp_bound (q_bounds hk).1.le (q_bounds hk).2 (hp_unit b)

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.extension_bound
#print axioms LQG.Phenomenology.ThiemannQuantum.sharp_attained
