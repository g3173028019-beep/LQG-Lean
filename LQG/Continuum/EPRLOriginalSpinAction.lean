
import LQG.SpinFoam.SpinorTangent
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace LQG.Continuum.EPRLOriginalSpinAction
noncomputable section
open LQG.SpinFoam Complex
open scoped ComplexConjugate

/-- Actual continuous-spin logarithm of the original coherent EPRL wedge
on its chosen local logarithm branch. It agrees with the original
quantized integrand's exponential, not a metric-only surrogate. -/
def localLogWedge (gamma j : ℝ) (a b xi eta : Spinor) : ℂ :=
  (2*(j:ℂ))*Complex.log (angular a b xi eta) +
    ((gamma*j*Real.log (sizeSq b/sizeSq a):ℝ):ℂ)*I

def spinCoefficient (gamma : ℝ) (a b xi eta : Spinor) : ℂ :=
  2*Complex.log (angular a b xi eta)+
    ((gamma*Real.log (sizeSq b/sizeSq a):ℝ):ℂ)*I

theorem local_log_original_quantized (gamma : ℝ) (n : ℕ) (a b xi eta : Spinor)
    (hn : angular a b xi eta≠0) :
    Complex.exp (localLogWedge gamma ((n:ℝ)/2) a b xi eta) =
      coherentKernel n (gamma*((n:ℝ)/2)) a b xi eta := by
  unfold localLogWedge coherentKernel
  rw [Complex.exp_add]
  have h : (2*((((n:ℝ)/2:ℝ):ℂ)))=(n:ℂ) := by push_cast; ring
  rw [h,Complex.exp_natCast_mul,Complex.exp_log hn,mul_comm]

theorem local_log_linear_spin (gamma j : ℝ) (a b xi eta : Spinor) :
    localLogWedge gamma j a b xi eta=(j:ℂ)*spinCoefficient gamma a b xi eta := by
  unfold localLogWedge spinCoefficient
  push_cast
  ring

/-- The independent physical spin coefficient is a genuine derivative
of the continuous original logarithmic phase. -/
theorem original_independent_spin_deriv (gamma j : ℝ) (a b xi eta : Spinor) :
    HasDerivAt (fun s : ℝ => localLogWedge gamma s a b xi eta)
      (spinCoefficient gamma a b xi eta) j := by
  simp_rw [local_log_linear_spin]
  simpa using (hasDerivAt_id' j).ofReal_comp.mul_const (spinCoefficient gamma a b xi eta)

def unitRay (z : Spinor) : Spinor := scale (((Real.sqrt (sizeSq z):ℝ):ℂ)⁻¹) z
def dualBack (z : Spinor) : Spinor := (conj z.2,-conj z.1)

theorem dualBack_physical (z : Spinor) : antipode (dualBack z)=z := by
  simp [dualBack,antipode]

theorem unitRay_is_unit {z : Spinor} (hz : z≠(0,0)) :
    sizeSq (unitRay z)=1 := by
  unfold unitRay
  rw [sizeSq_scale,normSq_inv,normSq_ofReal,Real.mul_self_sqrt (sizeSq_nonneg _),
    inv_mul_cancel₀ (sizeSq_pos hz).ne']

theorem actual_overlap_unitRay {z : Spinor} (hz : z≠(0,0)) :
    herm z (unitRay z)=(Real.sqrt (sizeSq z):ℂ) := by
  rw [unitRay,herm_scale_right,herm_self_size]
  have hs : (Real.sqrt (sizeSq z):ℝ)>0 := Real.sqrt_pos.2 (sizeSq_pos hz)
  have hsq : (Real.sqrt (sizeSq z):ℂ)^2=(sizeSq z:ℂ) := by
    exact_mod_cast Real.sq_sqrt (sizeSq_nonneg z)
  rw [←hsq]
  field_simp [show (Real.sqrt (sizeSq z):ℂ)≠0 by exact_mod_cast hs.ne']

theorem original_aligned_angular {a b : Spinor} (ha : a≠(0,0)) (hb : b≠(0,0)) :
    angular a b (unitRay a) (dualBack (unitRay b))=1 := by
  have h2 : herm (unitRay b) b=(Real.sqrt (sizeSq b):ℂ) := by
    rw [herm_swap,actual_overlap_unitRay hb,conj_ofReal]
  rw [angular,dualBack_physical,actual_overlap_unitRay ha,h2,←ofReal_mul,
    Real.sqrt_mul (sizeSq_nonneg _)]
  apply div_self
  exact_mod_cast (mul_pos (Real.sqrt_pos.2 (sizeSq_pos ha))
    (Real.sqrt_pos.2 (sizeSq_pos hb))).ne'

theorem original_aligned_spin_deriv (gamma j : ℝ) {a b : Spinor}
    (ha : a≠(0,0)) (hb : b≠(0,0)) :
    HasDerivAt (fun s : ℝ => localLogWedge gamma s a b (unitRay a) (dualBack (unitRay b)))
      (((gamma*Real.log (sizeSq b/sizeSq a):ℝ):ℂ)*I) j := by
  have h := original_independent_spin_deriv gamma j a b (unitRay a) (dualBack (unitRay b))
  simpa [spinCoefficient,original_aligned_angular ha hb] using h

/-- Actual log of the endpoint norm ratio equals the signed boost
determined by its hyperbolic Gram cosine. This is the identity used
when the actual geometric datum matches the true two conormals. -/
theorem log_ratio_signed_arcosh (q : ℝ) (hq : 0<q) :
    Real.log q = if 1≤q then Real.arcosh ((q+q⁻¹)/2)
      else -Real.arcosh ((q+q⁻¹)/2) := by
  have hcos := Real.cosh_log hq
  by_cases h : 1≤q
  · rw [if_pos h,←hcos,Real.arcosh_cosh (Real.log_nonneg h)]
  · have hneg : Real.log q≤0 := Real.log_nonpos hq.le (le_of_not_ge h)
    rw [if_neg h,←hcos,← Real.cosh_neg,Real.arcosh_cosh (neg_nonneg.mpr hneg),neg_neg]

/-- Native unit-normal path using the already verified physical spinLine. -/
def normalLine (z w : Spinor) (t:ℝ) : Spinor := unitRay (spinLine z w t)
theorem normal_line_zero (z w : Spinor) (hz : sizeSq z=1) : normalLine z w 0=z := by
  simp [normalLine,unitRay,hz,scale]

theorem unit_normal_right_deriv (z w : Spinor) (hz : sizeSq z=1) :
    HasDerivAt (fun t=>herm z (normalLine z w t))
      (herm z w-((herm z w).re:ℂ)) 0 := by
  have hN := spinLine_right_deriv z w z
  have hS := (spinLine_size_deriv z w).sqrt (by simp [hz])
  have hS' : HasDerivAt (fun t => (Real.sqrt (sizeSq (spinLine z w t)):ℂ))
      ((herm z w).re:ℂ) 0 := by
    simpa [hz] using hS.ofReal_comp
  have hD := hN.div hS' (by simp [hz])
  simp only [spinLine_zero,hz,herm_self_size,ofReal_one,Real.sqrt_one,one_pow,mul_one,one_mul,div_one] at hD
  have he (t:ℝ) : herm z (normalLine z w t) =
      herm z (spinLine z w t)/(Real.sqrt (sizeSq (spinLine z w t)):ℂ) := by
    rw [normalLine,unitRay,herm_scale_right,div_eq_mul_inv,mul_comm]
  convert hD using 1
  funext t
  exact he t

theorem unit_normal_left_deriv (z w : Spinor) (hz : sizeSq z=1) :
    HasDerivAt (fun t=>herm (normalLine z w t) z)
      (herm w z-((herm z w).re:ℂ)) 0 := by
  have hN := spinLine_left_deriv z w z
  have hS := (spinLine_size_deriv z w).sqrt (by simp [hz])
  have hS' : HasDerivAt (fun t => (Real.sqrt (sizeSq (spinLine z w t)):ℂ))
      ((herm z w).re:ℂ) 0 := by
    simpa [hz] using hS.ofReal_comp
  have hD := hN.div hS' (by simp [hz])
  simp only [spinLine_zero,hz,herm_self_size,ofReal_one,Real.sqrt_one,one_pow,mul_one,one_mul,div_one] at hD
  have he (t:ℝ) : herm (normalLine z w t) z =
      herm (spinLine z w t) z/(Real.sqrt (sizeSq (spinLine z w t)):ℂ) := by
    rw [normalLine,unitRay,herm_scale_left,map_inv₀,conj_ofReal,div_eq_mul_inv,mul_comm]
  convert hD using 1
  funext t
  exact he t

/-- The two actual incident angular log factors of a shared coherent
unit normal have opposite Berry connection. The derivative includes
normalization of the varied state, not only an arbitrary phase gauge. -/
theorem shared_unit_normal_cancels (z w : Spinor) (hz : sizeSq z=1) :
    HasDerivAt (fun t => Complex.log (herm z (normalLine z w t)) +
      Complex.log (herm (normalLine z w t) z)) 0 0 := by
  have hr := (unit_normal_right_deriv z w hz).clog_real
    (by rw [normal_line_zero z w hz,herm_self_size,hz,ofReal_one]; exact one_mem_slitPlane)
  have hl := (unit_normal_left_deriv z w hz).clog_real
    (by rw [normal_line_zero z w hz,herm_self_size,hz,ofReal_one]; exact one_mem_slitPlane)
  have he : herm z w+herm w z=2*((herm z w).re:ℂ) := by
    rw [herm_swap w z]
    apply Complex.ext <;> simp [mul_re,mul_im] <;> ring
  apply (hr.add hl).congr_deriv
  rw [normal_line_zero z w hz,herm_self_size,hz,ofReal_one,div_one,div_one]
  linear_combination he

/-- These identities state the actual normalized front/back angular
factors in the original coherent EPRL kernel. All dependence on the
other wedge endpoint and its ray cancels in the relative logarithm. -/
theorem actual_front_ratio (alpha : ℂ) (z q b eta : Spinor)
    (hz : sizeSq z=1) (h : angular (scale alpha z) b z eta≠0) :
    angular (scale alpha z) b q eta / angular (scale alpha z) b z eta =
      herm z q := by
  have he : angular (scale alpha z) b q eta =
      angular (scale alpha z) b z eta*herm z q := by
    rw [angular,angular,herm_scale_left,herm_scale_left,herm_self_size,hz,ofReal_one]
    ring
  rw [he]
  field_simp

theorem actual_back_ratio (beta : ℂ) (z q a xi : Spinor)
    (hz : sizeSq z=1) (h : angular a (scale beta z) xi (dualBack z)≠0) :
    angular a (scale beta z) xi (dualBack q) /
      angular a (scale beta z) xi (dualBack z)=herm q z := by
  have he : angular a (scale beta z) xi (dualBack q) =
      angular a (scale beta z) xi (dualBack z)*herm q z := by
    rw [angular,angular,dualBack_physical,dualBack_physical,
      herm_scale_right,herm_scale_right,herm_self_size,hz,ofReal_one]
    ring
  rw [he]
  field_simp

/-- Original relative logarithmic action on a matched physical seam:
two actual vertex angular factors, common physical spin j,
normal state varied in its normalized chart. The boost contributions
are unchanged at fixed internal frame/rays. -/
def sharedNormalAction (j : ℝ) (alpha beta : ℂ) (z w b eta a xi : Spinor)
    (t : ℝ) : ℂ :=
  (2*(j:ℂ)) *
    (Complex.log (angular (scale alpha z) b (normalLine z w t) eta /
      angular (scale alpha z) b z eta) +
     Complex.log (angular a (scale beta z) xi (dualBack (normalLine z w t)) /
      angular a (scale beta z) xi (dualBack z)))

theorem original_shared_normal_gradient_zero (j : ℝ) (alpha beta : ℂ)
    (z w b eta a xi : Spinor) (hz : sizeSq z=1)
    (ha : angular (scale alpha z) b z eta≠0)
    (hb : angular a (scale beta z) xi (dualBack z)≠0) :
    HasDerivAt (sharedNormalAction j alpha beta z w b eta a xi) 0 0 := by
  unfold sharedNormalAction
  simp_rw [actual_front_ratio alpha z _ b eta hz ha,
    actual_back_ratio beta z _ a xi hz hb]
  simpa using (shared_unit_normal_cancels z w hz).const_mul (2*(j:ℂ))

#print axioms local_log_original_quantized
#print axioms original_aligned_spin_deriv
#print axioms log_ratio_signed_arcosh
#print axioms shared_unit_normal_cancels
#print axioms original_shared_normal_gradient_zero
end
end LQG.Continuum.EPRLOriginalSpinAction
