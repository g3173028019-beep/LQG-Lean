import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Han 2612.40411v1 App. B.2–B.3, Eqs. (43),(45)–(47). Gaussian truncation
only. Compute the actual paired integrals rather than inputting the reported
coefficient. For one slowly varying plane the selected color axis sees
X1Y2-X2Y1: two independent Gaussian pairs with opposite couplings. -/
noncomputable section
open Real MeasureTheory
namespace LQG.Continuum.BoostGaussian

def paired (b t : ℝ) : ℝ :=
  ∫ x : ℝ, ∫ y : ℝ, Real.exp (-b*(x^2+y^2)+t*x*y)
def ratio (b t : ℝ) : ℝ := paired b t * paired b (-t) / (paired b 0)^2

private theorem inner {b : ℝ} (hb : 0 < b) (t x : ℝ) :
    (∫ y : ℝ, Real.exp (-b*(x^2+y^2)+t*x*y)) =
      Real.exp (-(b-t^2/(4*b))*x^2) * Real.sqrt (Real.pi/b) := by
  have h (y : ℝ) : Real.exp (-b*(x^2+y^2)+t*x*y) =
    Real.exp (-(b-t^2/(4*b))*x^2) * Real.exp (-b*(y-t*x/(2*b))^2) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hb.ne']
    <;> ring
  simp_rw [h]
  rw [MeasureTheory.integral_const_mul,
    integral_sub_right_eq_self (fun y : ℝ => Real.exp (-b*y^2)), integral_gaussian]

theorem paired_eval {b : ℝ} (hb : 0<b) (t : ℝ) :
    paired b t = Real.sqrt (Real.pi/b) * Real.sqrt (Real.pi/(b-t^2/(4*b))) := by
  unfold paired
  simp_rw [inner hb t]
  rw [MeasureTheory.integral_mul_const, integral_gaussian, mul_comm]

theorem ratio_eval {b t : ℝ} (hb : 0<b) (ht : t^2 < 4*b^2) :
    ratio b t = (4*b^2)/(4*b^2-t^2) := by
  have hc : 0 < b-t^2/(4*b) := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith
  have h0 : paired b 0 = Real.pi/b := by
    rw [paired_eval hb]
    simp [← sq, Real.sq_sqrt (div_nonneg Real.pi_pos.le hb.le)]
  unfold ratio
  rw [paired_eval hb, paired_eval hb, h0, neg_sq, ← sq, mul_pow,
    Real.sq_sqrt (div_nonneg Real.pi_pos.le hb.le),
    Real.sq_sqrt (div_nonneg Real.pi_pos.le hc.le)]
  field_simp [hb.ne',hc.ne', Real.pi_ne_zero, (sub_pos.mpr ht).ne']
  <;> ring

def precision (m g : ℝ) : ℝ := 3*m*(1+g^2)/4
def vertex (m g θ : ℝ) : ℝ := m*(1+g^2)*θ/8
def actionSquared (u : ℝ) : ℝ := Real.log (1-u/144)

/-- The exact normalized heat-kernel insertion in the independent Gaussian pair
model equals 1/(1-θ²/144). Only its quadratic coefficient is identified with
the full-amplitude shift in the paper; the higher coefficients belong to this truncation. -/
theorem truncated_boost_factor {m g θ : ℝ} (hm : 0<m) (hθ : θ^2<144) :
    ratio (precision m g) (vertex m g θ) = 1/(1-θ^2/144) := by
  let b := precision m g
  have hb : 0<b := by dsimp [b,precision]; positivity
  have hv : vertex m g θ = b*θ/6 := by dsimp [b,precision,vertex]; ring
  have ht : (b*θ/6)^2 < 4*b^2 := by
    nlinarith [mul_pos (sq_pos_of_pos hb) (sub_pos.mpr hθ)]
  rw [hv, ratio_eval hb ht]
  have h0 : 0 < 1-θ^2/144 := by linarith
  apply (div_eq_div_iff (sub_pos.mpr ht).ne' h0.ne').2
  ring

theorem shift_from_integral {m g θ : ℝ} (hm : 0<m) (hθ : θ^2<144) :
    -Real.log (ratio (precision m g) (vertex m g θ)) = actionSquared (θ^2) ∧
    2*deriv actionSquared 0 = -1/72 := by
  constructor
  · rw [truncated_boost_factor hm hθ]
    simp [actionSquared,one_div,Real.log_inv]
  · have hi : HasDerivAt (fun u : ℝ => 1-u/144) (-(1/144)) 0 := by
      simpa only [Pi.sub_def,zero_sub] using
        (hasDerivAt_const (0:ℝ) (1:ℝ)).sub ((hasDerivAt_id' (0:ℝ)).div_const 144)
    have hh := HasDerivAt.comp_of_eq (0:ℝ) (Real.hasDerivAt_log (x:=1) one_ne_zero) hi (by norm_num)
    have hr : deriv actionSquared 0 = -(1/144) := by
      change deriv (fun u : ℝ => Real.log (1-u/144)) 0 = _
      simpa only [Function.comp_def, inv_one,one_mul] using hh.deriv
    rw [hr]; norm_num

#print axioms paired_eval
#print axioms truncated_boost_factor
#print axioms shift_from_integral
end LQG.Continuum.BoostGaussian
