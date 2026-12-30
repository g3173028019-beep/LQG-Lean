import LQG.SpinFoam.CenteredBoostPhase

/-! Pointwise dephasing bound for the exact principal-series kernel. The
phase error is quadratic about the selected magnetic mean. -/
namespace LQG.SpinFoam.Magnetic
open Real Complex LQG.Continuum.BoostJet
noncomputable section

def magnitudeFactor(n:ℕ)(r:ℝ)(u:Polar):ℝ:=(Real.sqrt (A r u*A (-r) u)^(n+2))⁻¹
def phaseRemoval(ρ r:ℝ)(a:Polar):ℂ:=Complex.exp ((-(ρ/2*boostAngle r a):ℝ)*I)
def lossFactor(ρ r:ℝ):ℝ:=(ρ/2*angularRate*r)^2/2

theorem magnitude_interval(n:ℕ)(r:ℝ)(u:Polar):
    (Real.cosh r^(n+2))⁻¹ ≤ magnitudeFactor n r u ∧ magnitudeFactor n r u ≤ 1:=by
  have lo:=u.property.1;have hi:=u.property.2
  have o:u.val^2 ≤ 1:=by nlinarith [mul_nonneg (by linarith : 0 ≤ 1+u.val) (by linarith : 0 ≤ 1-u.val)]
  have id:A r u*A (-r) u=Real.cosh r^2-u.val^2*Real.sinh r^2:=by unfold A;rw [Real.cosh_neg,Real.sinh_neg];ring
  have l:1 ≤ A r u*A (-r) u:=by rw [id];nlinarith [Real.cosh_sq_sub_sinh_sq r,mul_nonneg (sub_nonneg.mpr o) (sq_nonneg (Real.sinh r))]
  have h:A r u*A (-r) u ≤ Real.cosh r^2:=by rw [id];exact sub_le_self _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have rr:1 ≤ Real.sqrt (A r u*A (-r) u):=by simpa using Real.sqrt_le_sqrt l
  have sr:Real.sqrt (A r u*A (-r) u) ≤ Real.cosh r:=(Real.sqrt_le_iff).mpr ⟨(Real.cosh_pos _).le,h⟩
  have p:0<Real.sqrt (A r u*A (-r) u):=lt_of_lt_of_le zero_lt_one rr
  constructor
  · exact (inv_le_inv₀ (pow_pos (Real.cosh_pos _) _) (pow_pos p _)).mpr (pow_le_pow_left₀ p.le sr _)
  · unfold magnitudeFactor;exact inv_le_one_of_one_le₀ (one_le_pow₀ rr)

theorem centered_kernel_real (n:ℕ)(ρ r:ℝ)(a u:Polar):
  (phaseRemoval ρ r a*K n ρ r u).re=magnitudeFactor n r u*Real.cos (ρ/2*(boostAngle r u-boostAngle r a)):=by
  have h:phaseRemoval ρ r a*K n ρ r u=↑(magnitudeFactor n r u)*Complex.exp ((ρ/2*(boostAngle r u-boostAngle r a):ℝ)*I):=by
    rw [phaseRemoval,kernel_shape,Real.log_div (apos _ _).ne' (apos _ _).ne']
    have d:boostAngle r u=Real.log (A r u)-Real.log (A (-r) u):=rfl
    simp only [←d,magnitudeFactor,Complex.ofReal_inv,Complex.ofReal_pow]
    rw [mul_div_assoc',←Complex.exp_add,div_eq_mul_inv,mul_comm]
    congr 2;push_cast;ring
  rw [h,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]

theorem centered_kernel_lower (n:ℕ)(ρ:ℝ){r:ℝ}(hr:0 ≤ r)(h1:r ≤ 1)(a u:Polar):
    (Real.cosh r^(n+2))⁻¹-lossFactor ρ r*(u.val-a.val)^2 ≤ (phaseRemoval ρ r a*K n ρ r u).re:=by
  let D:ℝ:=ρ/2*(boostAngle r u-boostAngle r a)
  have m:=magnitude_interval n r u
  have pos:0 ≤ magnitudeFactor n r u:=by unfold magnitudeFactor;positivity
  have cosine:1-D^2/2 ≤ Real.cos D:=Real.one_sub_sq_div_two_le_cos
  have lip:=centered_angle_lipschitz hr h1 u a
  have scale:=mul_le_mul_of_nonneg_left lip (abs_nonneg (ρ/2))
  have sqs:=pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) scale 2
  simp only [mul_pow,sq_abs] at sqs
  have angle:D^2/2 ≤ lossFactor ρ r*(u.val-a.val)^2:=by unfold D lossFactor;rw [mul_pow];nlinarith
  rw [centered_kernel_real];change _ ≤ magnitudeFactor n r u*Real.cos D
  apply le_trans _ (mul_le_mul_of_nonneg_left cosine pos)
  nlinarith [mul_nonneg (sub_nonneg.mpr m.2) (sq_nonneg D)]

#print axioms centered_kernel_lower
end
end LQG.SpinFoam.Magnetic
