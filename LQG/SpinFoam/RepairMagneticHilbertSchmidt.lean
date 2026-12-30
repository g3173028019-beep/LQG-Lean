import LQG.SpinFoam.MagneticSchatten
import Mathlib.Analysis.Real.Sqrt

/-! Collision-safe Hilbert–Schmidt envelope of the actual original
Cartan compressed minimal-K EPRL carrier. The entries are exactly
magneticTransfer, whose complete CP¹ projection and integral are
proved in MagneticTransfer.magnetic_reconstruction. This is the
local estimate used in global-schatten-bound.md. -/
namespace LQG.SpinFoam.Magnetic
open Finset MeasureTheory Set Complex
noncomputable section

def magneticTraceNorm (γ r : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1),‖magneticTransfer γ r n k‖
def magneticHS (γ r : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (∑ k ∈ range (n+1),‖magneticTransfer γ r n k‖^2)

lemma magneticHS_sq (γ r : ℝ) (n : ℕ) :
    magneticHS γ r n ^ 2 = ∑ k ∈ range (n+1),‖magneticTransfer γ r n k‖^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)

lemma magneticHS_le_trace (γ r : ℝ) (n : ℕ) :
    magneticHS γ r n ≤ magneticTraceNorm γ r n := by
  unfold magneticHS magneticTraceNorm
  apply Real.sqrt_le_iff.mpr
  refine ⟨sum_nonneg (fun _ _=>norm_nonneg _),?_⟩
  have hf (k : ℕ) (hk : k∈range (n+1)) :
      ‖magneticTransfer γ r n k‖ ≤ ∑ l ∈ range (n+1),‖magneticTransfer γ r n l‖ :=
    single_le_sum (fun _ _=>norm_nonneg _) hk
  calc
    _ ≤ ∑ k ∈ range (n+1), ‖magneticTransfer γ r n k‖ *
        (∑ l ∈ range (n+1),‖magneticTransfer γ r n l‖) := by
      apply sum_le_sum
      intro k hk
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (hf k hk) (norm_nonneg _)
    _ = _ := by rw [←sum_mul,pow_two]

lemma magneticHS_sq_le_trace (γ r : ℝ) (n : ℕ) :
    magneticHS γ r n ^ 2 ≤ magneticTraceNorm γ r n := by
  rw [magneticHS_sq,magneticTraceNorm]
  apply sum_le_sum
  intro k hk
  have h := transfer_contracts γ r (show k≤n from Nat.lt_succ_iff.mp (mem_range.mp hk))
  simpa [pow_two] using mul_le_of_le_one_right (norm_nonneg (magneticTransfer γ r n k)) h

lemma magneticTraceNorm_le_dim (γ r : ℝ) (n : ℕ) :
    magneticTraceNorm γ r n ≤ (n:ℝ)+1 := by
  unfold magneticTraceNorm
  calc
    _ ≤ ∑ _k ∈ range (n+1),(1:ℝ) := by
      exact sum_le_sum (fun k hk => transfer_contracts γ r (Nat.lt_succ_iff.mp (mem_range.mp hk)))
    _ = _ := by simp

/-- Strong small-distance estimate R^-1 for the genuine HS norm,
not the inadmissible R^-2 collision estimate obtained from trace alone. -/
theorem actual_HS_two_bounds (γ r : ℝ) {n : ℕ} (hn : 2≤n)
    (hr : 0<separation r) :
    magneticHS γ r n ≤ min (Real.sqrt ((n:ℝ)+1))
      (min (4/Real.sqrt (separation r)) (16/separation r)) := by
  have hs : 0≤magneticHS γ r n := Real.sqrt_nonneg _
  have ht := nuclear_away_identity γ r hn hr
  change magneticTraceNorm γ r n ≤ 16/separation r at ht
  refine le_min ?_ (le_min ?_ ((magneticHS_le_trace γ r n).trans ht))
  · apply (Real.le_sqrt hs (by positivity)).2
    exact (magneticHS_sq_le_trace γ r n).trans (magneticTraceNorm_le_dim γ r n)
  · have hb : magneticHS γ r n ≤ Real.sqrt (16/separation r) :=
      (Real.le_sqrt hs (by positivity)).2 ((magneticHS_sq_le_trace γ r n).trans ht)
    rw [Real.sqrt_div (by norm_num : (0:ℝ)≤16),show Real.sqrt 16=4 by
      rw [show (16:ℝ)=4^2 by norm_num,Real.sqrt_sq (by norm_num)]] at hb
    exact hb

def phiRadial (R : ℝ) : ℝ := R/Real.sinh R

lemma exp_cancel (r : ℝ) : Real.exp r*Real.exp (-r)=1 := by rw [←Real.exp_add]; simp
lemma scaled_midpoint (r t : ℝ) :
    productSize (separation r) (Real.exp (2*r)*t)=
      Real.exp (2*r)*((1+t)*(Real.exp (-2*r)+Real.exp (2*r)*t)) := by
  rw [←lengths_mul]
  have E : Real.exp (2*r)=Real.exp r*Real.exp r := by rw [←Real.exp_add]; ring_nf
  have Em : Real.exp (-2*r)=Real.exp (-r)*Real.exp (-r) := by rw [←Real.exp_add]; ring_nf
  have h1 : length r (Real.exp (2*r)*t)=Real.exp r*(1+t) := by
    unfold length
    rw [E]
    linear_combination (Real.exp r*t)*(exp_cancel r)
  have h2 : length (-r) (Real.exp (2*r)*t)=
      Real.exp r*(Real.exp (-2*r)+Real.exp (2*r)*t) := by
    unfold length
    rw [neg_neg,Em]
    linear_combination (-Real.exp (-r))*(exp_cancel r)
  rw [h1,h2,E]
  ring

/-- Exact scalar radial mass for the symmetric Cartan pair. -/
theorem midpoint_scalar_mass {r : ℝ} (hr : 0<r) :
    (∫ t in Ioi (0:ℝ),(productSize (separation r) t)⁻¹)=phiRadial (2*r) := by
  have h := integral_comp_mul_left_Ioi' (fun t=> (productSize (separation r) t)⁻¹)
    0 (Real.exp_pos (2*r))
  simp only [mul_zero,smul_eq_mul] at h
  rw [←h]
  simp_rw [scaled_midpoint, mul_inv, integral_const_mul]
  rw [←mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
  simp_rw [←mul_inv]
  rw [radial_Mobius_integral _ _ (Real.exp_pos _) (Real.exp_pos _) (by
    intro he
    have := Real.exp_injective he
    linarith), Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  unfold phiRadial
  rw [Real.sinh_eq]
  have hn : Real.exp (-2*r)=Real.exp (-(2*r)) := by congr 1; ring
  rw [hn]
  have he : Real.exp (-(2*r)) ≠ Real.exp (2*r) := by
    intro he
    have := Real.exp_injective he
    linarith
  have hp : Real.exp (2*r)-Real.exp (-(2*r)) ≠ 0 := sub_ne_zero.mpr he.symm
  have hm : Real.exp (-(2*r))-Real.exp (2*r) ≠ 0 := sub_ne_zero.mpr he
  field_simp [hp,hm]
  ring

lemma radialCap_le_scalar (c : ℝ) (hc : 0≤c) (n : ℕ) {t : ℝ} (ht : 0≤t) :
    radialCap c n t ≤ (productSize c t)⁻¹ := by
  have hs : 0≤Real.sqrt (productSize c t) := Real.sqrt_nonneg _
  have he : 1+t ≤ Real.sqrt (productSize c t) :=
    (Real.le_sqrt (by linarith) (productSize_pos hc ht).le).2 (by
      unfold productSize
      exact le_add_of_nonneg_right (mul_nonneg hc ht))
  have hp : (1+t)^n ≤ Real.sqrt (productSize c t)^n :=
    pow_le_pow_left₀ (by linarith) he n
  unfold radialCap
  apply (div_le_div_of_nonneg_right hp
    (mul_nonneg (productSize_pos hc ht).le (pow_nonneg hs _))).trans_eq
  rw [div_eq_mul_inv,mul_inv]
  have hn : Real.sqrt (productSize c t)^n ≠ 0 :=
    pow_ne_zero _ (Real.sqrt_pos.mpr (productSize_pos hc ht)).ne'
  field_simp

/-- Every physical spin, including n=0,1. This is not a bound obtained
by dropping the angular integrals without retaining their normalization. -/
theorem magneticTraceNorm_le_scalar (γ : ℝ) {r : ℝ} (hr : 0<r) (n : ℕ) :
    magneticTraceNorm γ r n ≤ ((n:ℝ)+1)*phiRadial (2*r) := by
  have hs : IntegrableOn (fun t : ℝ => (productSize (separation r) t)⁻¹) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [midpoint_scalar_mass hr,phiRadial]
    exact (div_pos (by positivity) (Real.sinh_pos_iff.mpr (by positivity))).ne'
  apply (trace_norm_cap γ r n).trans
  rw [←midpoint_scalar_mass hr]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono_of_nonneg
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact cap_nonneg (sep_nonneg _) (le_of_lt ht) _
  · exact hs
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact radialCap_le_scalar _ (sep_nonneg _) _ (le_of_lt ht)

lemma separation_sinh (r : ℝ) : separation r=4*Real.sinh r^2 := by
  unfold separation
  rw [Real.cosh_two_mul]
  nlinarith [Real.cosh_sq_sub_sinh_sq r]

/-- A single global spherical HS envelope of the original transfer
with the collision-safe 1/R singularity and exponential Lorentz tail. -/
theorem actual_HS_spherical_envelope (γ : ℝ) {r : ℝ} (hr : 0<r) (n : ℕ) :
    magneticHS γ r n ≤
      (32*(1+Real.cosh 1)) * phiRadial (2*r) * (1+if 2*r≤1 then 1/(2*r) else 0) := by
  have hR : 0<2*r := by positivity
  have hφ : 0<phiRadial (2*r) := div_pos hR (Real.sinh_pos_iff.mpr hR)
  by_cases hn : 2≤n
  · have ht := actual_HS_two_bounds γ r hn (by rw [separation_sinh]; positivity)
    by_cases hsmall : 2*r≤1
    · rw [if_pos hsmall]
      have H := (le_min_iff.mp (le_min_iff.mp ht).2).1
      have Hsep : Real.sqrt (separation r)=2*Real.sinh r := by
        rw [separation_sinh,Real.sqrt_mul (by norm_num : (0:ℝ)≤4),Real.sqrt_sq (Real.sinh_pos_iff.mpr hr).le]
        rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]
      rw [Hsep] at H
      apply H.trans
      unfold phiRadial
      rw [Real.sinh_two_mul]
      have hcosh : Real.cosh r≤Real.cosh 1 :=
        Real.cosh_le_cosh.mpr (by rw [abs_of_pos hr,abs_of_nonneg (by norm_num)]; linarith)
      have hh : 0<Real.sinh r := Real.sinh_pos_iff.mpr hr
      have hc : 0<Real.cosh r := Real.cosh_pos r
      field_simp [ne_of_gt hr,ne_of_gt hh,ne_of_gt hc]
      nlinarith [mul_nonneg (show 0≤Real.cosh 1 by positivity) hr.le]
    · rw [if_neg hsmall,add_zero,mul_one]
      have H := (le_min_iff.mp (le_min_iff.mp ht).2).2
      rw [separation_sinh] at H
      apply H.trans
      have hh : 0<Real.sinh r := Real.sinh_pos_iff.mpr hr
      have hc : 0<Real.cosh r := Real.cosh_pos r
      have hs : r≤Real.sinh r := (Real.self_le_sinh_iff.mpr hr.le)
      have hc2 : Real.cosh r ≤ 1+Real.sinh r := by
        nlinarith [Real.cosh_sq_sub_sinh_sq r]
      unfold phiRadial
      rw [Real.sinh_two_mul]
      field_simp [ne_of_gt hr,ne_of_gt hh,ne_of_gt hc]
      have hr2 : 1/2<r := by linarith
      have hc3 : Real.cosh r ≤ 3*Real.sinh r := by linarith
      have hmul : Real.sinh r/2 ≤ r*Real.sinh r := by nlinarith [mul_nonneg (sub_nonneg.mpr hr2.le) hh.le]
      nlinarith [mul_nonneg (Real.cosh_pos 1).le (mul_nonneg hr.le hh.le)]
  · have H := (magneticHS_le_trace γ r n).trans (magneticTraceNorm_le_scalar γ hr n)
    have hn' : (n:ℝ)+1≤2 := by
      have hh : n≤1 := by omega
      exact_mod_cast (show n+1≤2 by omega)
    apply H.trans
    have J : 1≤1+if 2*r≤1 then 1/(2*r) else 0 := by
      split_ifs
      · linarith [show 0≤1/(2*r) by positivity]
      · linarith
    have K : (n:ℝ)+1≤32*(1+Real.cosh 1) := by linarith [Real.cosh_pos 1]
    exact (mul_le_mul_of_nonneg_right K hφ.le).trans
      (le_mul_of_one_le_right (by positivity) J)

#print axioms actual_HS_two_bounds
#print axioms midpoint_scalar_mass
#print axioms magneticTraceNorm_le_scalar
#print axioms actual_HS_spherical_envelope
end
end LQG.SpinFoam.Magnetic
