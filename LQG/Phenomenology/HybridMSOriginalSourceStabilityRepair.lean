import LQG.Phenomenology.HybridMSOriginalHardyLimitRepair
import LQG.Phenomenology.HybridMSOriginalCompactMapRepair

/-! Actual source weighted neighboring difference and the previous
odd MS inverse energy stability, in the true closed form norm. -/
namespace LQG.Phenomenology.HybridMSOriginalSourceStabilityRepair
open HybridMSOriginalHardyLimitRepair (sourceDiff actual_parity_inverse_energy)
open HybridMSOriginalEnergyRepair (Geo chi grad chi_sq grad_sq norm_sub_sq)
open HybridMSOriginalCompactMapRepair (geo_summable)
open HybridMSOriginalParityInverseRepair (oddCharge physicalInverse)
open scoped BigOperators ENNReal
local instance : Fact (1≤(2:ℝ≥0∞)) := ⟨by norm_num⟩
set_option maxHeartbeats 400000

noncomputable def datum (c : ℝ) (z : ℕ→ℂ) (n : ℕ) : ℂ :=
  if n=0 then 0 else chi z n/(Complex.I*(Real.sqrt c:ℂ)*(n:ℂ))

/-- The exact reduced source difference, retaining the true factor
n(n+1) and original i√c rather than a continuum derivative. -/
theorem actual_source_diff_formula (c : ℝ) (hc : 0<c) (z : ℕ→ℂ) (n : ℕ) :
    datum c z (n+2)-datum c z (n+1) =
      (Complex.I*(Real.sqrt c:ℂ))⁻¹*
        ((chi z (n+2)-chi z (n+1))/((n:ℂ)+2)-
          chi z (n+1)/(((n:ℂ)+1)*((n:ℂ)+2))) := by
  have hs : (Real.sqrt c:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.2 hc).ne'
  have h1 : (n:ℂ)+1≠0 := by exact_mod_cast (by positivity : 0<(n:ℝ)+1).ne'
  have h2 : (n:ℂ)+2≠0 := by exact_mod_cast (by positivity : 0<(n:ℝ)+2).ne'
  simp only [datum,if_neg (by omega : n+2≠0),if_neg (by omega : n+1≠0),Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat]
  field_simp [hs,h1,h2,Complex.I_ne_zero]
  <;> ring

lemma actual_scaled_difference_scalar (k : ℝ) (hk : 0<k) (u v : ℂ) :
    k^3*‖(v-u)/((k+1:ℝ):ℂ)-u/((k*(k+1):ℝ):ℂ)‖^2≤
      2*(k*‖v-u‖^2+‖u‖^2/k) := by
  have hk1 : 0<k+1 := by linarith
  have ht := norm_sub_sq ((v-u)/((k+1:ℝ):ℂ)) (u/((k*(k+1):ℝ):ℂ))
  rw [norm_div,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hk1,abs_of_pos (mul_pos hk hk1),div_pow,div_pow] at ht
  calc
    _ ≤ k^3*(2*(‖v-u‖^2/(k+1)^2+‖u‖^2/(k*(k+1))^2)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ _ := by
      have h1 : k^2≤(k+1)^2 := by nlinarith
      have h2 : k^3/(k+1)^2≤k :=
        (div_le_iff₀ (by positivity)).2 (by nlinarith [mul_le_mul_of_nonneg_left h1 hk.le])
      have h3 : k^3/(k*(k+1))^2≤1/k := by
        apply (div_le_iff₀ (by positivity)).2
        field_simp [hk.ne']
        nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0≤k^2)]
      calc
        _ = 2*(k^3/(k+1)^2*‖v-u‖^2+
          k^3/(k*(k+1))^2*‖u‖^2) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply add_le_add (mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖v-u‖))
          rw [show ‖u‖^2/k=(1/k)*‖u‖^2 by ring]
          exact mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖u‖)

/-- With the actual Q row and original physical source z, the weighted
difference is bounded by the true energy on its neighboring bond and
the actual ordinary Hilbert component, not a separate assumed bound. -/
theorem actual_source_weighted_diff (c : ℝ) (hc : 0<c) (z : ℕ→ℂ) (n : ℕ) :
    ((n:ℝ)+1)^3*(sourceDiff (datum c z) n)^2 ≤
      (2/c)*(‖grad c z (n+1)‖^2/c+‖z (n+1)‖^2) := by
  unfold sourceDiff
  rw [actual_source_diff_formula c hc z n,norm_mul,mul_pow,norm_inv,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg c),inv_pow,Real.sq_sqrt hc.le]
  have h := actual_scaled_difference_scalar ((n:ℝ)+1) (by positivity)
    (chi z (n+1)) (chi z (n+2))
  have he : ((n:ℝ)+1+1)= (n:ℝ)+2 := by ring
  rw [he] at h
  push_cast at h
  try simp only [Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_ofNat] at h
  have hs : ‖chi z (n+1)‖^2/((n:ℝ)+1)=‖z (n+1)‖^2 := by
    rw [chi_sq,Nat.cast_add,Nat.cast_one]
    field_simp
  rw [hs] at h
  rw [grad_sq c z (n+1) hc.le]
  have hq : ((n:ℝ)+1)*‖chi z (n+2)-chi z (n+1)‖^2 ≤
      c*(((n+1:ℕ):ℝ)+1/2)*‖chi z (n+1+1)-chi z (n+1)‖^2/c := by
    rw [show n+1+1=n+2 by omega,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ ((n:ℝ)+1+1/2)*‖chi z (n+2)-chi z (n+1)‖^2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = _ := by field_simp
  calc
    _ = c⁻¹*(((n:ℝ)+1)^3*‖(chi z (n+2)-chi z (n+1))/((n:ℂ)+2)-
      chi z (n+1)/(((n:ℂ)+1)*((n:ℂ)+2))‖^2) := by ring
    _ ≤ c⁻¹*(2*(((n:ℝ)+1)*‖chi z (n+2)-chi z (n+1)‖^2+‖z (n+1)‖^2)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      have hh := mul_le_mul_of_nonneg_left (add_le_add_right hq (‖z (n+1)‖^2)) (by positivity : 0≤2*c⁻¹)
      convert hh using 1 <;> ring

/-- Full actual source stability in the true energy norm: the
literal compatible decaying parity construction is controlled by the
original Q energy and Hilbert norm of the actual source. -/
theorem actual_parity_source_stability (c : ℝ) (hc : 0<c) (z : Geo)
    (hQ : Summable (fun n=>‖grad c z n‖^2))
    (hd : Summable (fun n=>‖datum c z n‖))
    (hds : Summable (datum c z)) (hcompat : oddCharge (datum c z)=0) :
    Summable (fun n=>‖grad c (physicalInverse (datum c z)) n‖^2) ∧
      (∑' n,‖grad c (physicalInverse (datum c z)) n‖^2)≤
        4*((∑' n,‖grad c z n‖^2)/c+(∑' n,‖z n‖^2)) := by
  have hQ1 := (summable_nat_add_iff 1).mpr hQ
  have hz1 := (summable_nat_add_iff 1).mpr (geo_summable z)
  have hdom := ((hQ1.div_const c).add hz1).mul_left (2/c)
  have hw := hdom.of_nonneg_of_le (fun n=>by positivity) (actual_source_weighted_diff c hc z)
  have hi := actual_parity_inverse_energy c hc.le (datum c z) hd hds hcompat hw
  refine ⟨hi.1,hi.2.trans ?_⟩
  have hdSum := hw.tsum_le_tsum (actual_source_weighted_diff c hc z) hdom
  rw [tsum_mul_left, (hQ1.div_const c).tsum_add hz1,tsum_div_const] at hdSum
  have hQle : (∑' n,‖grad c z (n+1)‖^2)≤∑' n,‖grad c z n‖^2 := by
    rw [hQ.tsum_eq_zero_add]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hzle : (∑' n,‖z (n+1)‖^2)≤∑' n,‖z n‖^2 := by
    rw [(geo_summable z).tsum_eq_zero_add]
    exact le_add_of_nonneg_left (sq_nonneg _)
  calc
    _ ≤ 2*c*((2/c)*((∑' n,‖grad c z (n+1)‖^2)/c+(∑' n,‖z (n+1)‖^2))) :=
      mul_le_mul_of_nonneg_left hdSum (by positivity)
    _ = 4*((∑' n,‖grad c z (n+1)‖^2)/c+(∑' n,‖z (n+1)‖^2)) := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_right hQle hc.le) hzle) (by norm_num)

#print axioms actual_source_diff_formula
#print axioms actual_source_weighted_diff
#print axioms actual_parity_source_stability
end LQG.Phenomenology.HybridMSOriginalSourceStabilityRepair
