import LQG.Geometry.GeneralCoherentPhase
import LQG.Geometry.CoherentSaddleError
namespace LQG.Geometry.GeneralCoherentError
noncomputable section
open Complex Matrix
open LQG.Kinematics.Graph
open LQG.Geometry.GeneralCoherentHaar
open LQG.Geometry.GeneralCoherentEnvelope
open LQG.Geometry.GeneralCoherentPhase
open LQG.Geometry.CoherentSaddleEnvelope (loss loss_nonneg)
open LQG.Geometry.CoherentSaddlePhase (radius radius_sq radius_nonneg)
open LQG.Geometry.CoherentSaddleError (power_difference)
variable {ι:Type} [Fintype ι] [DecidableEq ι]
def amplitude (u:ι→SU2) (g:SU2) := max 0 (base u g).re
def errorConstant (ι:Type) [Fintype ι] : ℝ := (Fintype.card ι:ℝ)^3+(realConstant ι)^2

theorem realConstant_nonneg (ι:Type) [Fintype ι] : 0 ≤ realConstant ι := by unfold realConstant; positivity
theorem errorConstant_nonneg (ι:Type) [Fintype ι] : 0 ≤ errorConstant ι := by unfold errorConstant; positivity

theorem amp_nonneg (u:ι→SU2) (g:SU2) : 0 ≤ amplitude u g := le_max_left _ _

theorem amp_cont (u:ι→SU2) : Continuous (amplitude u) := by
  have h : base u = kernel (equalSpins 1) u := by funext g;rw [base_power,pow_one]
  unfold amplitude
  rw [h]
  exact continuous_const.max (Complex.continuous_re.comp (kernel_cont _ _))

theorem amp_lower (u:ι→SU2) (he:Even (Fintype.card ι)) (g:SU2) : 1-realConstant ι*loss g ≤ amplitude u g := (even_base_real_lower u he g).trans (le_max_right _ _)

theorem base_upper (u:ι→SU2) (γ:ℝ) (h:FrameLower u γ) (g:SU2) : ‖base u g‖ ≤ Real.exp (-(γ/2)*loss g) := by
  have hh:=kernel_envelope u γ h 1 g
  simpa only [base_power,pow_one,Nat.cast_one,mul_one] using hh

theorem amp_upper (u:ι→SU2) (γ:ℝ) (h:FrameLower u γ) (g:SU2) : amplitude u g ≤ Real.exp (-(γ/2)*loss g) := max_le (Real.exp_nonneg _) ((Complex.re_le_norm _).trans (base_upper u γ h g))

theorem clip_bound (u:ι→SU2) (he:Even (Fintype.card ι)) (g:SU2) : |(base u g).re-amplitude u g| ≤ (realConstant ι)^2*radius g^3 := by
  have hC:=realConstant_nonneg ι
  have hr:=radius_nonneg g
  by_cases h:0 ≤ (base u g).re
  · rw [amplitude,max_eq_right h,sub_self,abs_zero];positivity
  · have hneg:=lt_of_not_ge h
    rw [amplitude,max_eq_left hneg.le,sub_zero,abs_of_neg hneg]
    have hl:=even_base_real_lower u he g
    rw [←radius_sq] at hl
    have hA:1 ≤ realConstant ι*radius g^2 := by linarith only [hneg,hl]
    have hr2:radius g^2 ≤ radius g := by
      rw [pow_two]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (radius_le_one g) hr
    have hB:1 ≤ realConstant ι*radius g := hA.trans (mul_le_mul_of_nonneg_left hr2 hC)
    have hm:=mul_le_mul_of_nonneg_left hB (mul_nonneg hC (sq_nonneg (radius g)))
    nlinarith only [hl,hm]

theorem distance_bound (u:ι→SU2) (he:Even (Fintype.card ι)) (hc:Closed u) (g:SU2) : ‖base u g-(amplitude u g:ℂ)‖ ≤ errorConstant ι*radius g^3 := by
  have h : base u g-(amplitude u g:ℂ)=(((base u g).re-amplitude u g:ℝ):ℂ)+Complex.I*((base u g).im:ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [h]
  calc
    _ ≤ ‖(((base u g).re-amplitude u g:ℝ):ℂ)‖+‖Complex.I*((base u g).im:ℂ)‖ := norm_add_le _ _
    _ = |(base u g).re-amplitude u g|+|(base u g).im| := by simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (realConstant ι)^2*radius g^3+(Fintype.card ι:ℝ)^3*radius g^3 := add_le_add (clip_bound u he g) (imag_closed u hc g)
    _ = _ := by unfold errorConstant;ring

theorem complex_error (u:ι→SU2) (he:Even (Fintype.card ι)) (hc:Closed u) (γ:ℝ) (hf:FrameLower u γ) (k:ℕ) (g:SU2) :
  ‖kernel (equalSpins (k+1)) u g-(amplitude u g:ℂ)^(k+1)‖ ≤ errorConstant ι*(k+1:ℝ)*radius g^3*Real.exp (-(γ/2)*(k:ℝ)*loss g) := by
  let r:=Real.exp (-(γ/2)*loss g)
  have hr:0 ≤ r:=Real.exp_nonneg _
  have hz : ‖base u g‖ ≤ r := base_upper u γ hf g
  have hw : ‖(amplitude u g:ℂ)‖ ≤ r := by rw [Complex.norm_of_nonneg (amp_nonneg u g)];exact amp_upper u γ hf g
  rw [base_power]
  calc
    _ ≤ (k+1:ℝ)*r^k*‖base u g-(amplitude u g:ℂ)‖ := power_difference hr hz hw k
    _ ≤ (k+1:ℝ)*r^k*(errorConstant ι*radius g^3) := mul_le_mul_of_nonneg_left (distance_bound u he hc g) (by positivity)
    _ = _ := by
      dsimp [r]
      rw [←Real.exp_natCast_mul]
      rw [show (k:ℝ)*(-(γ/2)*loss g)=-(γ/2)*(k:ℝ)*loss g by ring]
      ring

theorem real_error (u:ι→SU2) (he:Even (Fintype.card ι)) (hc:Closed u) (γ:ℝ) (hf:FrameLower u γ) (k:ℕ) (g:SU2) :
  amplitude u g^(k+1)-(kernel (equalSpins (k+1)) u g).re ≤ errorConstant ι*(k+1:ℝ)*radius g^3*Real.exp (-(γ/2)*(k:ℝ)*loss g) := by
  have h: amplitude u g^(k+1)-(kernel (equalSpins (k+1)) u g).re = -((kernel (equalSpins (k+1)) u g-(amplitude u g:ℂ)^(k+1)).re) := by simp only [←Complex.ofReal_pow,Complex.sub_re,Complex.ofReal_re];ring
  rw [h]
  exact ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans (complex_error u he hc γ hf k g)
#print axioms distance_bound
#print axioms complex_error
#print axioms real_error
end
end LQG.Geometry.GeneralCoherentError
