import LQG.Geometry.CoherentSaddlePhase

namespace LQG.Geometry.CoherentSaddleError
noncomputable section
open Complex Matrix
open LQG.Kinematics.Graph LQG.SpinFoam.Edge
open LQG.Geometry.CoherentHaarNorm LQG.Geometry.NondegenerateCoherentTetra
open LQG.Geometry.CoherentSaddleEnvelope LQG.Geometry.CoherentSaddlePhase

def amplitude (g:SU2) : ℝ := max 0 (base g).re

theorem amplitude_nonneg (g:SU2) : 0≤amplitude g := le_max_left _ _

theorem amplitude_lower (g:SU2) : 1-3*loss g≤amplitude g := (real_bound g).trans (le_max_right _ _)

theorem amplitude_upper (g:SU2) : amplitude g≤Real.exp (-(10/9)*loss g) := by
  have h:=kernel_envelope 1 g
  norm_num at h
  apply max_le (Real.exp_nonneg _)
  exact (Complex.re_le_norm (base g)).trans (by simpa only [base, neg_mul] using h)

theorem clipping_bound (g:SU2) : |(base g).re-amplitude g|≤6*radius g^3 := by
  by_cases h:0≤(base g).re
  · simp [amplitude,h,max_eq_right h];positivity [radius_nonneg g]
  · have hneg : (base g).re<0 := lt_of_not_ge h
    rw [amplitude,max_eq_left hneg.le,sub_zero,abs_of_neg hneg]
    have hs : 1/2≤radius g := by
      have hl:=real_bound g
      have h2 : 1/3≤loss g := by linarith only [hl,hneg]
      apply (sq_le_sq₀ (by norm_num) (radius_nonneg g)).mp
      rw [radius_sq]
      linarith only [h2]
    have hm : radius g^2*(1/2)≤radius g^2*radius g := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    have h3 : -(base g).re≤3*loss g := by linarith only [real_bound g]
    rw [←radius_sq] at h3
    linarith only [hm,h3,show radius g^3=radius g^2*radius g by ring]

theorem distance_bound (g:SU2) : ‖base g-(amplitude g:ℂ)‖≤8*radius g^3 := by
  have h : base g-(amplitude g:ℂ)=(((base g).re-amplitude g:ℝ):ℂ)+Complex.I*((base g).im:ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [h]
  calc
    _ ≤ ‖(((base g).re-amplitude g:ℝ):ℂ)‖+‖Complex.I*((base g).im:ℂ)‖ := norm_add_le _ _
    _ = |(base g).re-amplitude g|+|(base g).im| := by simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := by linarith only [clipping_bound g,imag_bound g]

theorem power_difference {z w:ℂ} {r:ℝ} (hr:0≤r) (hz:‖z‖≤r) (hw:‖w‖≤r) (k:ℕ) :
    ‖z^(k+1)-w^(k+1)‖≤(k+1:ℝ)*r^k*‖z-w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : z^(k+1+1)-w^(k+1+1)=(z^(k+1)-w^(k+1))*z+w^(k+1)*(z-w) := by rw [pow_succ z,pow_succ w];ring
    change ‖z^(k+1+1)-w^(k+1+1)‖≤_ 
    rw [h]
    calc
      _ ≤ ‖(z^(k+1)-w^(k+1))*z‖+‖w^(k+1)*(z-w)‖ := norm_add_le _ _
      _ = ‖z^(k+1)-w^(k+1)‖*‖z‖+‖w‖^(k+1)*‖z-w‖ := by rw [norm_mul,norm_mul,norm_pow]
      _ ≤ ((k+1:ℝ)*r^k*‖z-w‖)*r+r^(k+1)*‖z-w‖ := add_le_add
        (mul_le_mul ih hz (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw _) (norm_nonneg _))
      _ = _ := by push_cast;rw [pow_succ];ring

theorem complex_error (k:ℕ) (g:SU2) :
    ‖kernel (pairedSpins (k+1) (k+1)) dirs g-(amplitude g:ℂ)^(k+1)‖≤
      8*(k+1:ℝ)*radius g^3*Real.exp (-(10/9)*(k:ℝ)*loss g) := by
  let r:=Real.exp (-(10/9)*loss g)
  have hr:0≤r:=Real.exp_nonneg _
  have hz : ‖base g‖≤r := by simpa [base,r] using kernel_envelope 1 g
  have hw : ‖(amplitude g:ℂ)‖≤r := by rw [Complex.norm_of_nonneg (amplitude_nonneg g)];exact amplitude_upper g
  rw [kernel_power]
  calc
    _ ≤ (k+1:ℝ)*r^k*‖base g-(amplitude g:ℂ)‖ := power_difference hr hz hw k
    _ ≤ (k+1:ℝ)*r^k*(8*radius g^3) := mul_le_mul_of_nonneg_left (distance_bound g) (by positivity)
    _ = _ := by
      dsimp [r]
      rw [←Real.exp_natCast_mul]
      have h : (k:ℝ)*(-(10/9)*loss g)=-(10/9)*(k:ℝ)*loss g := by ring
      rw [h]
      ring

theorem real_error (k:ℕ) (g:SU2) :
    amplitude g^(k+1)-(kernel (pairedSpins (k+1) (k+1)) dirs g).re≤
      8*(k+1:ℝ)*radius g^3*Real.exp (-(10/9)*(k:ℝ)*loss g) := by
  have h: amplitude g^(k+1)-(kernel (pairedSpins (k+1) (k+1)) dirs g).re =
    -((kernel (pairedSpins (k+1) (k+1)) dirs g-(amplitude g:ℂ)^(k+1)).re) := by simp only [←Complex.ofReal_pow,Complex.sub_re,Complex.ofReal_re];ring
  rw [h]
  exact ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans (complex_error k g)

#print axioms distance_bound
#print axioms power_difference
#print axioms real_error
end
end LQG.Geometry.CoherentSaddleError
