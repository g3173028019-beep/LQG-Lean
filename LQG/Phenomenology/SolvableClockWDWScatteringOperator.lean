import LQG.Phenomenology.SolvableClockWDWEulerProduct
import LQG.Phenomenology.SolvableClockWDWPhaseCurvature
import LQG.Phenomenology.SolvableClockWDWFlux

/-! # Log-volume observable under physical reflection
The actual reflection coefficient is the ratio of the two nonzero plane-wave
coefficients of the standing wave. Folding the negative k branch to k>0
leaves a sign for its log-volume differential, irrelevant to a dispersion. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open Complex Filter
open scoped ComplexConjugate
noncomputable section

def reflect (k:ℝ):ℂ:= -(Gamma (1-I*k)/Gamma (1+I*k))
def scatter (f:ℝ→ℂ) (k:ℝ):ℂ:=reflect k*f k
def position (f:ℝ→ℂ)(k:ℝ):ℂ:= -I*deriv f k

theorem reflection_from_modes {k:ℝ}(hk:0<k):
    (traveling k/(2*I))/(conj (traveling k/(2*I)))=reflect k:=by
  have w:=LQG.Phenomenology.ClockReturn.Quadrature.weight_pos hk
  have E:conj (gphase k)=Gamma (1+I*k):=by rw [gphase,←Gamma_conj];simp
  have n:(4*k/(Real.pi*Real.sqrt (firstWeight k)):ℝ)≠0:=by positivity
  unfold traveling reflect;rw [map_div₀,map_mul,conj_ofReal,E]
  simp only [map_ofNat,map_mul,conj_I]
  rw [div_div_div_comm,mul_div_mul_left _ _ (ofReal_ne_zero.mpr n)]
  unfold gphase;field_simp [I_ne_zero]

theorem reflect_eq(k:ℝ):reflect k= -phaseUnit (phase k):=by rw [reflect,gamma_phase_lift]

theorem reflect_unit(k:ℝ):‖reflect k‖=1:=by
  rw [reflect_eq,norm_neg,phaseUnit,Complex.norm_exp];simp [Complex.mul_re,Complex.mul_im]

theorem reflect_deriv(k:ℝ):
    HasDerivAt reflect (2*I*(delayPhase k)*reflect k) k:=by
  rw [show reflect=(fun x=> -phaseUnit (phase x)) from funext reflect_eq]
  have h:=(((((phase_deriv k).ofReal_comp).const_mul (2:ℂ)).mul_const I).cexp).neg
  apply h.congr_deriv;unfold phaseUnit;ring

theorem scatter_conjugation {f:ℝ→ℂ}{k:ℝ}(hf:DifferentiableAt ℝ f k):
    position (scatter f) k=reflect k*(position f k+2*(delayPhase k)*f k):=by
  have H:HasDerivAt (scatter f) ((2*I*(delayPhase k)*reflect k)*f k+reflect k*deriv f k) k:=
    (reflect_deriv _).mul hf.hasDerivAt
  rw [position,H.deriv,position];linear_combination (norm:=ring_nf) -(2*(delayPhase k:ℂ)*reflect k*f k)*(I_sq)

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.reflection_from_modes
#print axioms LQG.Phenomenology.ClockReturn.WDW.scatter_conjugation
