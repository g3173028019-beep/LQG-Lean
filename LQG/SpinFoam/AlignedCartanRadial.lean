import LQG.SpinFoam.WedgeLaplaceKernel
import LQG.SpinFoam.CartanPropagator

/-! Reduction of an actual Lorentzian highest-weight coherent propagator
to the half-line. The sink is `(0,-1)` so its ε-dual equals `(1,0)`;
there is no hidden (-1)^n. Parameter a=e^{-2r} is positive even for r<0. -/
namespace LQG.SpinFoam.Laplace
open Complex Real Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ComplexConjugate
noncomputable section

def radialParam (r:ℝ):ℝ:=Real.exp (-2*r)
def oscillation (γ r:ℝ) (n:ℕ) : ℂ:=Complex.exp (↑(γ*((n:ℝ)/2)*r)*I)

theorem polar_complex (f:ℝ→ℂ) : (∫z:ℂ,f (‖z‖^2))=(Real.pi:ℂ)*∫t in Ioi (0:ℝ),f t := by
  have sub : (∫t in Ioi (0:ℝ),↑(2*t)*f (t^2))=∫t in Ioi (0:ℝ),f t := by
    simpa [show (2:ℝ)-1=1 by norm_num,Real.rpow_two,Complex.real_smul] using
      (integral_comp_rpow_Ioi_of_pos (g:=f) (show (0:ℝ)<2 by norm_num))
  calc
    _ = ∫x in Ioi (0:ℝ)×ˢ Ioo (-π) π,(x.1:ℂ)*f (|x.1|^2) := by
      rw [←Complex.integral_comp_polarCoord_symm,polarCoord_target]
      simp [Complex.norm_polarCoord_symm,Complex.real_smul]
    _ = (∫t in Ioi (0:ℝ),↑t*f (t^2))*(∫_ in Ioo (-π) π,(1:ℂ)) := by
      rw [←setIntegral_prod_mul,volume_eq_prod];simp [sq_abs]
    _ = (2*(π:ℂ))*(∫t in Ioi (0:ℝ),↑t*f (t^2)) := by
      rw [integral_const,measureReal_restrict_apply MeasurableSet.univ]
      simp [volume_real_Ioo_of_le (show -π≤π by linarith [pi_pos]),Complex.real_smul];ring
    _ = _ := by rw [←sub];simp_rw [ofReal_mul,ofReal_ofNat,mul_assoc,integral_const_mul];ring

theorem axis_density (γ r:ℝ) (n:ℕ) (z:ℂ) :
    chartDensity γ n 1 (cartanFrame r) (1,0) (0,-1) z=
      (oscillation γ r n*(Real.exp (-r):ℂ))*reduced (radialParam r) γ n (‖z‖^2) := by
  let t:=‖z‖^2
  let a:=radialParam r
  have hp:0<1+t:=by dsimp [t];positivity
  have hq:0<1+a*t:=by dsimp [a,radialParam,t];positivity
  have ha : Real.exp r*a=Real.exp (-r) := by dsimp [a,radialParam];rw [←Real.exp_add];ring_nf
  have fac : Real.exp r+Real.exp (-r)*t=Real.exp r*(1+a*t) := by rw [←ha];ring
  have raw : herm (transport 1 (chart z)) (1,0)*herm (antipode (0,-1)) (transport (cartanFrame r) (chart z))=
      (Real.exp (r/2):ℂ) := by simp [-Complex.ofReal_exp,herm,transport,chart,cartanFrame,antipode]
  have prodlog : Real.log ((1+t)*(Real.exp r*(1+a*t)))=Real.log (1+t)+r+Real.log (1+a*t) := by
    rw [Real.log_mul hp.ne' (mul_pos (Real.exp_pos _) hq).ne',Real.log_mul (Real.exp_pos _).ne' hq.ne',Real.log_exp];ring
  have ang : angular (transport 1 (chart z)) (transport (cartanFrame r) (chart z)) (1,0) (0,-1)=
      (Real.exp (-(Real.log (1+t)+Real.log (1+a*t))/2):ℂ) := by
    rw [angular,raw,unitChartSize,cartanChartSize,show ‖z‖^2=t from rfl,fac,←ofReal_div]
    apply congrArg ofReal
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (mul_pos hp (mul_pos (Real.exp_pos _) hq)),prodlog,←Real.exp_sub]
    congr 1;ring
  have ratlog : Real.log ((Real.exp r*(1+a*t))/(1+t))=r+Real.log (1+a*t)-Real.log (1+t) := by
    rw [Real.log_div (mul_pos (Real.exp_pos _) hq).ne' hp.ne',Real.log_mul (Real.exp_pos _).ne' hq.ne',Real.log_exp]
  have hden : (↑((1+t)*(Real.exp r*(1+a*t))):ℂ)⁻¹=↑(Real.exp (-r))*↑(amp a t) := by
    simp only [amp,Real.exp_neg,ofReal_inv,ofReal_mul,mul_inv_rev];ring
  rw [chartDensity,eprlIntegrand,coherentKernel,ang,unitChartSize,cartanChartSize,show ‖z‖^2=t from rfl,fac,ratlog,div_eq_mul_inv,hden]
  change _=(oscillation γ r n*↑(Real.exp (-r)))*reduced a γ n t
  rw [reduced,oscillation,ofReal_exp,←Complex.exp_natCast_mul,phase]
  rw [show ((n:ℂ)*(↑(-(Real.log (1+t)+Real.log (1+a*t))/2)+↑(γ*(Real.log (1+a*t)-Real.log (1+t))/2)*I))=
      ↑(γ*((n:ℝ)/2)*(r+Real.log (1+a*t)-Real.log (1+t)))*I + (n:ℂ)*↑(-(Real.log (1+t)+Real.log (1+a*t))/2) - ↑(γ*((n:ℝ)/2)*r)*I by push_cast;ring]
  rw [Complex.exp_sub,Complex.exp_add];field_simp [Complex.exp_ne_zero]

def axisProp (γ r:ℝ) (n:ℕ):ℂ:=∫z:ℂ,chartDensity γ n 1 (cartanFrame r) (1,0) (0,-1) z

theorem exact_halfLine (γ r:ℝ) (n:ℕ) : axisProp γ r n =
    oscillation γ r n*(Real.exp (-r):ℂ)*(Real.pi:ℂ)*∫t in Ioi (0:ℝ),reduced (radialParam r) γ n t := by
  unfold axisProp;simp_rw [axis_density];rw [integral_const_mul,polar_complex];ring

#print axioms polar_complex
#print axioms axis_density
#print axioms exact_halfLine
end
end LQG.SpinFoam.Laplace
