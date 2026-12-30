import LQG.SpinFoam.LorentzTransport
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The actual complex Lorentzian propagator integrand before its projective
measure and the convention-dependent face prefactor. Barrett et al.
arXiv:0907.2440v4, displayed formula immediately before Eq. (17). -/
namespace LQG.SpinFoam

open Complex
open scoped ComplexConjugate
noncomputable section

theorem sizeSq_nonneg (z : Spinor) : 0 ≤ sizeSq z :=
  add_nonneg (normSq_nonneg _) (normSq_nonneg _)

theorem herm_swap (a b : Spinor) : herm a b = conj (herm b a) := by
  simp only [herm,map_add,map_mul,conj_conj]
  ring

def angular (a b xi eta : Spinor) : ℂ :=
  (herm a xi * herm (antipode eta) b) / (Real.sqrt (sizeSq a * sizeSq b) : ℝ)

theorem angular_normSq (a b xi eta : Spinor) :
    normSq (angular a b xi eta) = wedgeRatio a b xi eta := by
  unfold angular wedgeRatio projection
  rw [normSq_div, normSq_mul, normSq_ofReal, Real.mul_self_sqrt
    (mul_nonneg (sizeSq_nonneg a) (sizeSq_nonneg b))]
  rw [herm_swap (antipode eta) b, normSq_conj, div_mul_div_comm]

theorem angular_scale {c : ℂ} (hc : c ≠ 0) (a b xi eta : Spinor) :
    angular (scale c a) (scale c b) xi eta = angular a b xi eta := by
  unfold angular
  rw [herm_scale_left,herm_scale_right,sizeSq_scale,sizeSq_scale]
  have hs : (normSq c * sizeSq a) * (normSq c * sizeSq b) =
      (normSq c)^2 * (sizeSq a * sizeSq b) := by ring
  rw [hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (normSq_nonneg _), ofReal_mul,
    normSq_eq_conj_mul_self]
  have hn : conj c * herm a xi * (c * herm (antipode eta) b) =
      (conj c * c) * (herm a xi * herm (antipode eta) b) := by ring
  rw [hn,mul_div_mul_left]
  exact mul_ne_zero (by simpa using hc) hc

/-- For doubled SU(2) spin n=2j and continuous Lorentzian label p; EPRL takes p=γj.
The first factor is exp(i p log(||Z_b||² / ||Z_a||²)), a real logarithm. -/
def coherentKernel (n : ℕ) (p : ℝ) (a b xi eta : Spinor) : ℂ :=
  exp (↑(p * Real.log (sizeSq b / sizeSq a)) * I) * angular a b xi eta ^ n

theorem coherentKernel_normSq (n : ℕ) (p : ℝ) (a b xi eta : Spinor) :
    normSq (coherentKernel n p a b xi eta) = wedgeRatio a b xi eta ^ n := by
  unfold coherentKernel
  rw [normSq_mul, map_pow, angular_normSq, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
  simp

theorem coherentKernel_scale (n : ℕ) (p : ℝ) {c : ℂ} (hc : c ≠ 0) (a b xi eta : Spinor) :
    coherentKernel n p (scale c a) (scale c b) xi eta = coherentKernel n p a b xi eta := by
  unfold coherentKernel
  rw [angular_scale hc,sizeSq_scale,sizeSq_scale,mul_div_mul_left _ _ (normSq_pos.mpr hc).ne']

def eprlIntegrand (γ : ℝ) (n : ℕ) (X Y : Frame) (z xi eta : Spinor) : ℂ :=
  coherentKernel n (γ*((n : ℝ)/2)) (transport X z) (transport Y z) xi eta

theorem eprlIntegrand_projective (γ : ℝ) (n : ℕ) (X Y : Frame) {c : ℂ}
    (hc : c ≠ 0) (z xi eta : Spinor) :
    eprlIntegrand γ n X Y (scale c z) xi eta = eprlIntegrand γ n X Y z xi eta := by
  simp [eprlIntegrand, transport_scale, coherentKernel_scale _ _ hc]

theorem eprlIntegrand_normSq (γ : ℝ) (n : ℕ) (X Y : Frame) (z xi eta : Spinor) :
    normSq (eprlIntegrand γ n X Y z xi eta) = lorentzRatio X Y z xi eta ^ n :=
  coherentKernel_normSq ..

#print axioms angular_normSq
#print axioms eprlIntegrand_projective
#print axioms eprlIntegrand_normSq
end
end LQG.SpinFoam
