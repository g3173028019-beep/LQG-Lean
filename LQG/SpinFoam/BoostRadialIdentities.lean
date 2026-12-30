import LQG.SpinFoam.MagneticTransfer

/-! Algebraic coordinates for a symmetric Cartan pair and a rescaled
single-endpoint Laplace integral. -/
namespace LQG.SpinFoam.Magnetic
open Complex Laplace
noncomputable section

def boostX(r t:ℝ):ℝ:=1+Real.exp (2*r)*t
def boostY(r t:ℝ):ℝ:=1+radialParam (2*r)*(Real.exp (2*r)*t)
theorem boostX_pos(r:ℝ){t:ℝ}(ht:0≤t):0<boostX r t:=by unfold boostX;positivity
theorem boostY_pos(r:ℝ){t:ℝ}(ht:0≤t):0<boostY r t:=by unfold boostY radialParam;positivity

private theorem radial_coeff(r:ℝ):Real.exp r*radialParam (2*r)*Real.exp (2*r)=Real.exp (-r):=by
  unfold radialParam;rw [←Real.exp_add,←Real.exp_add];congr 1;ring
theorem length_Y(r t:ℝ):length r t=Real.exp r*boostY r t:=by
  unfold length boostY;linear_combination -t*(radial_coeff r)
theorem length_X(r t:ℝ):length (-r) t=Real.exp (-r)*boostX r t:=by
  have el:Real.exp (-r)*Real.exp (2*r)=Real.exp r:=by rw [←Real.exp_add];congr 1;ring
  unfold length boostX;rw [neg_neg];linear_combination -t*el
theorem size_XY(r t:ℝ):productSize (separation r) t=boostX r t*boostY r t:=by
  rw [←lengths_mul,length_X,length_Y,mul_mul_mul_comm,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
theorem logXY(r:ℝ){t:ℝ}(ht:0≤t):Real.log (length r t/length (-r) t)=
    2*r+Real.log (boostY r t)-Real.log (boostX r t):=by
  have hx:=boostX_pos r ht;have hy:=boostY_pos r ht
  rw [length_Y r t,length_X r t,Real.log_div (mul_pos (Real.exp_pos _) hy).ne' (mul_pos (Real.exp_pos _) hx).ne',
    Real.log_mul (Real.exp_pos _).ne' hy.ne',Real.log_mul (Real.exp_pos _).ne' hx.ne',Real.log_exp,Real.log_exp];ring
theorem sqrt_log_exp (X Y:ℝ)(hx:0<X)(hy:0<Y)(n:ℕ):
  (↑(Real.sqrt (X*Y)):ℂ)^n=Complex.exp ((n:ℂ)*↑((Real.log X+Real.log Y)/2)):=by
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (mul_pos hx hy),Real.log_mul hx.ne' hy.ne',ofReal_exp,←Complex.exp_natCast_mul]
  congr 2;push_cast;ring

theorem exponential_factor (γ R x y:ℝ)(n:ℕ):
  Complex.exp (↑(γ*((n:ℝ)/2)*(R+y-x))*I)*(Complex.exp ((n:ℂ)*↑((x+y)/2)))⁻¹=
    Complex.exp (↑(γ*((n:ℝ)/2)*R)*I)*Complex.exp ((n:ℂ)*((↑(-(x+y)/2):ℂ)+↑(γ*(y-x)/2)*I)):=by
  rw [←Complex.exp_neg,←Complex.exp_add,←Complex.exp_add];congr 1;push_cast;ring

#print axioms exponential_factor
end
end LQG.SpinFoam.Magnetic
