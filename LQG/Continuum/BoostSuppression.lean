import LQG.Continuum.BoostJetTransfer
/-! Strict global suppression of a nonzero Lorentz boost, not just a
negative Hessian near zero. The phase is retained in the microscopic
amplitude; only the rigorous upper estimate discards it. -/
noncomputable section
open Complex Real Set MeasureTheory Filter
namespace LQG.Continuum.BoostJet
def sqRap (r:ℝ):ℝ:=(Real.sinh r)^2
def repel (r:ℝ):ℝ:=sqRap r/(1+sqRap r)
theorem repel_range (r:ℝ):0  ≤  repel r ∧ repel r<1:=by
  unfold repel sqRap
  constructor
  · positivity
  · apply (div_lt_one (by positivity)).mpr;linarith
theorem repel_pos {r:ℝ}(h:r≠0):0<repel r:=by
  unfold repel sqRap; have hh:Real.sinh r≠0:=by simpa using h
  exact div_pos (sq_pos_of_ne_zero hh) (by positivity)
theorem radial_product (r:ℝ)(u:Polar):A r u*A (-r) u=1+sqRap r*(1-u.val^2):=by
  unfold A sqRap;rw [Real.cosh_neg,Real.sinh_neg]
  linear_combination Real.cosh_sq_sub_sinh_sq r
private theorem reciprocal_secant {a x:ℝ}(ha:0  ≤  a)(hx:0  ≤  x)(hx':x  ≤  1):
     1/(1+a*x)  ≤  1-a/(1+a)*x:=by
  have P:0<1+a*x:=by positivity
  apply (div_le_iff₀ P).mpr
  field_simp [show 0<1+a by positivity]
  nlinarith [mul_nonneg (sq_nonneg a) (mul_nonneg hx (sub_nonneg.mpr hx'))]
theorem angular_kernel_cap (n:ℕ)(rho r:ℝ)(u:Polar):
    ‖K n rho r u‖  ≤  1-repel r*(1-u.val^2):=by
  have h:|u.val| ≤ 1:=abs_le.mpr u.property
  have hx:0  ≤  1-u.val^2:=by nlinarith [(sq_le_one_iff_abs_le_one _).mpr h]
  have hp:1  ≤  A r u*A (-r) u:=by rw [radial_product];have:=mul_nonneg (sq_nonneg (Real.sinh r)) hx;unfold sqRap;linarith
  have H:1  ≤  Real.sqrt (A r u*A (-r) u):=Real.one_le_sqrt.mpr hp
  rw [kernel_shape,norm_div,Complex.norm_exp_ofReal_mul_I,norm_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply le_trans _ (reciprocal_secant (a:=sqRap r) (sq_nonneg _) hx (by nlinarith [sq_nonneg u.val]))
  rw [←radial_product]
  apply div_le_div_of_nonneg_left zero_le_one (by linarith)
  calc A r u*A (-r) u=(Real.sqrt (A r u*A (-r) u))^2 :=(Real.sq_sqrt (by linarith)).symm
       _  ≤  _:=pow_le_pow_right₀ H (by omega)
theorem magnetic_cap {n k:ℕ}(hk:k ≤ n)(rho r:ℝ):
    ‖V n k (K n rho r)‖  ≤  1-repel r*(1-rawMoment n k 2):=by
  let F:=base n k
  let U:=fun t:ℝ=>(angular t).val^2
  have fi:=base_int hk
  have ui:IntegrableOn (fun t=>F t*U t) (Ioi (0:ℝ)):=by
    apply fi.mul_bdd ((continuous_subtype_val.comp angular_continuous).pow 2).aestronglyMeasurable (c:=1)
    apply Eventually.of_forall;intro t
    change ‖(angular t).val^2‖ ≤ 1;rw [Real.norm_of_nonneg (sq_nonneg _)];exact ((sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr (angular t).property))
  have B:(n+1:ℝ)*(∫t in Ioi (0:ℝ),F t)=1:=by simpa [moment,momentDensity,F] using moment_zero hk
  have cap:= (fi.const_mul (1-repel r)).add (ui.const_mul (repel r))
  unfold V
  rw [norm_mul,show ‖(n:ℂ)+1‖=(n:ℝ)+1 by rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by positivity)]]
  have T:‖∫t in Ioi (0:ℝ),(F t:ℂ)*K n rho r (angular t)‖  ≤ 
       ∫t in Ioi (0:ℝ),(1-repel r)*F t+repel r*(F t*U t):=by
    apply norm_integral_le_of_norm_le cap
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have pos:0  ≤  F t:=by dsimp [F,base];have pt:0<t:=ht;positivity
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg pos]
    have e:=mul_le_mul_of_nonneg_left (angular_kernel_cap n rho r (angular t)) pos
    dsimp [U];linarith
  apply (mul_le_mul_of_nonneg_left T (by positivity:(0:ℝ)  ≤  n+1)).trans_eq
  rw [integral_add (fi.const_mul _) (ui.const_mul _),integral_const_mul,integral_const_mul]
  change ((n:ℝ)+1)*(_*(∫t in Ioi 0,F t)+_*∫t in Ioi 0,F t*U t)=1-repel r*(1-((n:ℝ)+1)*∫t in Ioi 0,F t*U t)
  linear_combination (1-repel r)*B
theorem spin_half_uniform {k:ℕ}(hk:k ≤ 1)(rho r:ℝ):‖V 1 k (K 1 rho r)‖  ≤  1-(2/3)*repel r:=by
  have h:=magnetic_cap hk rho r
  rw [angular_square hk] at h;interval_cases k <;>norm_num at h ⊢ <;> linarith
#print axioms spin_half_uniform
end LQG.Continuum.BoostJet
