import LQG.Phenomenology.SolvableClockWDWFlux
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # mLQC-I quantum modes: finite-momentum normalization in the 2019 source
Assanioussi–Dapor–Liegener–Pawłowski, arXiv:1906.05315v1, (46) and
(D19) write respectively a leading normalization and a Fourier/Gamma
expression. This leaf compares exactly those printed coefficients, not
an independent proof of the paper's full quantizer or a change of cosmology. -/
namespace LQG.Phenomenology.ThiemannQuantum
open LQG.Phenomenology.ClockReturn.WDW Real Complex Filter
open scoped Topology ComplexConjugate
noncomputable section

def appendixNorm(k:ℝ):ℝ:=4*Real.sqrt 2/Real.sqrt Real.pi*‖Gamma (I*(k:ℂ))‖*Real.sinh (Real.pi*k/2)
def leadingNorm(k:ℝ):ℝ:=4/Real.sqrt k
def qMode(k:ℝ):ℝ:=Real.exp (-Real.pi*k)

theorem phaseGamma_sq {k:ℝ}(hk:0<k):‖Gamma (I*(k:ℂ))‖^2=Real.pi/(k*Real.sinh (Real.pi*k)):=by
  let z:=I*(k:ℂ)
  have hz:z≠0:=mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hk.ne')
  have c:conj z= -z:=by dsimp [z];simp
  have H:gphase k=(-z)*conj (Gamma z):=by
    change Gamma (1-z)=_;rw [show 1-z= -z+1 by ring,Gamma_add_one _ (neg_ne_zero.mpr hz),←c,Gamma_conj]
  have t:=gamma_flux hk
  rw [H,norm_mul,norm_neg,norm_conj,show ‖z‖=k by dsimp [z];rw [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hk.le],mul_pow] at t
  change ‖Gamma z‖^2=_
  field_simp [hk.ne',(Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hk)).ne'] at t ⊢
  linear_combination t

theorem tanh_at (x:ℝ):Real.tanh x=(1-Real.exp (-2*x))/(1+Real.exp (-2*x)):=by
  rw [show -2*x= -x-x by ring,Real.exp_sub,Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq]
  field_simp [(Real.exp_pos x).ne',(show Real.exp x+Real.exp (-x)≠0 by positivity)]

theorem appendix_sq {k:ℝ}(hk:0<k):appendixNorm k^2=16/k*Real.tanh (Real.pi*k/2):=by
  let h:=Real.pi*k/2
  have hp:0<h:=by dsimp [h];positivity
  have s:=Real.sinh_pos_iff.mpr hp
  have c:=Real.cosh_pos h
  unfold appendixNorm
  rw [mul_pow,mul_pow,div_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt Real.pi_pos.le,phaseGamma_sq hk]
  change _*Real.sinh h^2=_*Real.tanh h
  rw [show Real.pi*k=2*h by dsimp [h];ring,Real.sinh_two_mul,Real.tanh_eq_sinh_div_cosh]
  field_simp [Real.pi_ne_zero,hk.ne',s.ne',c.ne'];ring

theorem exact_normalization {k:ℝ}(hk:0<k):appendixNorm k=leadingNorm k*Real.sqrt (Real.tanh (Real.pi*k/2)):=by
  have t:0<Real.tanh (Real.pi*k/2):=by rw [Real.tanh_eq_sinh_div_cosh];exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _)
  have d:0≤appendixNorm k:=by unfold appendixNorm;positivity [Real.sinh_pos_iff.mpr (show 0<Real.pi*k/2 by positivity)]
  apply (sq_eq_sq₀ d (show 0≤_ by unfold leadingNorm;positivity)).mp
  rw [appendix_sq hk,mul_pow,Real.sq_sqrt t.le,leadingNorm,div_pow,Real.sq_sqrt hk.le];ring

theorem normalization_deficit {k:ℝ}(hk:0<k):1-(appendixNorm k/leadingNorm k)^2=2*qMode k/(1+qMode k):=by
  have l:leadingNorm k≠0:=by unfold leadingNorm;positivity
  rw [exact_normalization hk,mul_div_cancel_left₀ _ l,Real.sq_sqrt (by rw [Real.tanh_eq_sinh_div_cosh];positivity [Real.sinh_pos_iff.mpr (show 0<Real.pi*k/2 by positivity),Real.cosh_pos (Real.pi*k/2)]),tanh_at]
  rw [show -2*(Real.pi*k/2)= -Real.pi*k by ring]
  unfold qMode;field_simp [show 1+Real.exp (-Real.pi*k)≠0 by positivity];ring

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.exact_normalization
#print axioms LQG.Phenomenology.ThiemannQuantum.normalization_deficit
