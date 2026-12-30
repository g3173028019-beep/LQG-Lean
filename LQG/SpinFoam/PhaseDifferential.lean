import LQG.SpinFoam.SpinorTangent
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Derivative of the physical coherent wedge at a pair of aligned boundary
rays. Both the phase of the normalized spin projections and the independent
boost logarithm are differentiated on the actual spinor line. -/
namespace LQG.SpinFoam
open Complex
open scoped ComplexConjugate
noncomputable section

theorem sqrt_size_tangent {z : Spinor} (w : Spinor) (hz : z≠(0,0)) :
    HasDerivAt (fun s => Real.sqrt (sizeSq (spinLine z w s)))
      (Real.sqrt (sizeSq z)*(covSlope z w).re) 0 := by
  have h := (spinLine_size_deriv z w).sqrt (by simpa using (sizeSq_pos hz).ne')
  apply h.congr_deriv
  rw [spinLine_zero,← slope_real_mul hz w]
  have hs := Real.sq_sqrt (sizeSq_nonneg z)
  have hp := Real.sqrt_pos.mpr (sizeSq_pos hz)
  field_simp
  nlinarith [congrArg (fun r : ℝ => r*(covSlope z w).re) hs]

private theorem angular_factor_tangent (N : ℝ → ℂ) (v k : ℂ) (hN : HasDerivAt N (v*k) 0)
    (hv : N 0=v) {z : Spinor} (w : Spinor) (hz : z≠(0,0)) :
    HasDerivAt (fun s => N s / (Real.sqrt (sizeSq (spinLine z w s)):ℝ))
      ((v / (Real.sqrt (sizeSq z):ℝ)) * (k - ((covSlope z w).re:ℂ))) 0 := by
  have hp : ((Real.sqrt (sizeSq z):ℝ):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (sizeSq_pos hz)).ne'
  have H := hN.div (sqrt_size_tangent w hz).ofReal_comp (by simpa using hp)
  apply H.congr_deriv
  rw [hv,spinLine_zero,ofReal_mul]
  field_simp

theorem angular_tangent {a b xi eta : Spinor} (α β : Spinor) (ha : a≠(0,0)) (hb : b≠(0,0))
    (hx : ∃ c,xi=scale c a) (hy : ∃ c,antipode eta=scale c b) :
    HasDerivAt (fun s => angular (spinLine a α s) (spinLine b β s) xi eta)
      (angular a b xi eta * (I * ((covSlope b β).im-(covSlope a α).im:ℝ))) 0 := by
  let u := covSlope a α
  let v := covSlope b β
  have A := angular_factor_tangent (fun s => herm (spinLine a α s) xi) (herm a xi) (conj u)
    (by rw [mul_comm,← left_aligned_slope α ha hx];exact spinLine_left_deriv ..)
    (by simp) α ha
  have B := angular_factor_tangent (fun s => herm (antipode eta) (spinLine b β s))
    (herm (antipode eta) b) v
    (by rw [mul_comm,← right_aligned_slope β hb hy];exact spinLine_right_deriv ..)
    (by simp) β hb
  have e (x y : Spinor) : angular x y xi eta =
    (herm x xi/(Real.sqrt (sizeSq x):ℝ))*(herm (antipode eta) y/(Real.sqrt (sizeSq y):ℝ)) := by
      rw [angular,Real.sqrt_mul (sizeSq_nonneg _),ofReal_mul,div_mul_div_comm]
  simp_rw [e]
  apply (A.fun_mul B).congr_deriv
  simp only [spinLine_zero]
  have hs : (conj u-(u.re:ℂ)) + (v-(v.re:ℂ))=I*(↑(v.im-u.im):ℂ) := by
    apply Complex.ext <;> simp [mul_re,mul_im] <;> ring
  change _ = _*(I*(↑(v.im-u.im):ℂ))
  rw [←hs]
  dsimp only [u,v]
  ring

theorem relative_log_tangent {a b : Spinor} (α β : Spinor) (ha : a≠(0,0)) (hb : b≠(0,0)) :
    HasDerivAt (fun s => Real.log (sizeSq (spinLine b β s) / sizeSq (spinLine a α s)))
      (2*((covSlope b β).re-(covSlope a α).re)) 0 := by
  have hp := sizeSq_pos ha
  have hq := sizeSq_pos hb
  have H := ((spinLine_size_deriv b β).div (spinLine_size_deriv a α) (by simpa using hp.ne')).log
    (by simpa using (div_pos hq hp).ne')
  apply H.congr_deriv
  simp only [Pi.div_apply,spinLine_zero]
  rw [←slope_real_mul ha α,←slope_real_mul hb β]
  field_simp [hp.ne',hq.ne'] <;> ring

def spinPhaseSlope (n : ℕ) (p : ℝ) (d : ℂ) : ℝ := (n:ℝ)*d.im+2*p*d.re

theorem full_wedge_tangent (n : ℕ) (p : ℝ) {a b xi eta : Spinor} (α β : Spinor)
    (ha : a≠(0,0)) (hb : b≠(0,0)) (hx : ∃ c,xi=scale c a) (hy : ∃ c,antipode eta=scale c b) :
    HasDerivAt (fun s => coherentKernel (n+1) p (spinLine a α s) (spinLine b β s) xi eta)
      (coherentKernel (n+1) p a b xi eta * (I * (spinPhaseSlope (n+1) p (covSlope b β-covSlope a α):ℝ))) 0 := by
  have Hphase := ((((relative_log_tangent α β ha hb).const_mul p).ofReal_comp).mul_const I).cexp
  have Hangle := (angular_tangent α β ha hb hx hy).fun_pow (n+1)
  unfold coherentKernel
  apply (Hphase.fun_mul Hangle).congr_deriv
  simp only [spinLine_zero,spinPhaseSlope,Nat.add_sub_cancel,Complex.sub_re,Complex.sub_im]
  push_cast
  rw [pow_succ]
  ring

#print axioms angular_tangent
#print axioms full_wedge_tangent
end
end LQG.SpinFoam
