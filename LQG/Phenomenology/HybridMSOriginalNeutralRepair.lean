import LQG.Phenomenology.HybridMSOriginalGreenRepair
import LQG.Phenomenology.GowdyOriginalTriadTailRepair
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Actual published inverse-volume factor of the massive MS normalized
background, on n≥1, ε=4. The two shifted cube roots are n±1/4, not a
replacement V^(-1). Derive Y=V²p and the actual finite threshold
neutralization estimates used in the damped polynomial source construction. -/
namespace LQG.Phenomenology.HybridMSOriginalNeutralRepair
open HybridMSOriginalGreenRepair (resistance resistance_succ resistance_log_bounds resistance_nonneg)
open GowdyOriginalTriadTailRepair (cubeRoot cubeRoot_cube cubeRoot_sq)
open scoped BigOperators
set_option maxHeartbeats 500000

noncomputable def rootDifference (n : ℕ) : ℝ :=
  cubeRoot ((n:ℝ)+1/4)-cubeRoot ((n:ℝ)-1/4)

/-- The positive constant D absorbs the exact fixed dimensional prefactor
and V_*^(7/3). The n-dependence of the published Y is explicit. -/
noncomputable def Y (D : ℝ) (n : ℕ) : ℝ := D*(n:ℝ)^2*rootDifference n

/-- Exact positive shifted cube-root difference and both inverse-two-thirds
bounds of the physical inverse-volume factor. -/
theorem rootDifference_bounds (n : ℕ) (hn : 0 < n) :
    1/(12*(n:ℝ)^(2/3:ℝ)) ≤ rootDifference n ∧
      rootDifference n ≤ 1/(2*(n:ℝ)^(2/3:ℝ)) := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let a := cubeRoot ((n:ℝ)+1/4)
  let b := cubeRoot ((n:ℝ)-1/4)
  have ha : 0 ≤ a := Real.rpow_nonneg (by linarith) _
  have hb : 0 ≤ b := Real.rpow_nonneg (by linarith) _
  have hab : b≤a := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have ha3 := cubeRoot_cube ((n:ℝ)+1/4) (by linarith)
  have hb3 := cubeRoot_cube ((n:ℝ)-1/4) (by linarith)
  change a^3=(n:ℝ)+1/4 at ha3
  change b^3=(n:ℝ)-1/4 at hb3
  have hf : (a-b)*(a^2+a*b+b^2)=1/2 := by
    calc
      (a-b)*(a^2+a*b+b^2)=a^3-b^3 := by ring
      _ = 1/2 := by linarith
  have hlow : (n:ℝ)^(2/3:ℝ) ≤ a^2 := by
    rw [cubeRoot_sq _ (by linarith)]
    exact Real.rpow_le_rpow hn0.le (by linarith) (by norm_num)
  have haup : a^2 ≤ 2*(n:ℝ)^(2/3:ℝ) := by
    rw [cubeRoot_sq _ (by linarith)]
    calc
      ((n:ℝ)+1/4)^(2/3:ℝ) ≤ (2*(n:ℝ))^(2/3:ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = (2:ℝ)^(2/3:ℝ)*(n:ℝ)^(2/3:ℝ) := Real.mul_rpow (by norm_num) hn0.le
      _ ≤ 2*(n:ℝ)^(2/3:ℝ) := mul_le_mul_of_nonneg_right
        (by simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (2/3:ℝ)≤1))
        (Real.rpow_nonneg hn0.le _)
  have hdenlo : (n:ℝ)^(2/3:ℝ) ≤ a^2+a*b+b^2 := by
    linarith [mul_nonneg ha hb,sq_nonneg b]
  have hdenhi : a^2+a*b+b^2 ≤ 6*(n:ℝ)^(2/3:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hab ha, pow_le_pow_left₀ hb hab 2]
  change 1/(12*(n:ℝ)^(2/3:ℝ))≤a-b ∧ a-b≤1/(2*(n:ℝ)^(2/3:ℝ))
  have hp := Real.rpow_pos_of_pos hn0 (2/3)
  constructor
  · apply (div_le_iff₀ (mul_pos (by norm_num) hp)).2
    nlinarith [mul_le_mul_of_nonneg_left hdenhi (sub_nonneg.mpr hab)]
  · apply (le_div_iff₀ (mul_pos (by norm_num) hp)).2
    nlinarith [mul_le_mul_of_nonneg_left hdenlo (sub_nonneg.mpr hab)]

theorem Y_bounds (D : ℝ) (n : ℕ) (hD : 0<D) (hn : 0<n) :
    (D/12)*(n:ℝ)^(4/3:ℝ) ≤ Y D n ∧ Y D n ≤ (D/2)*(n:ℝ)^(4/3:ℝ) := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hl,hu⟩ := rootDifference_bounds n hn
  have hp : (n:ℝ)^2/((n:ℝ)^(2/3:ℝ)) = (n:ℝ)^(4/3:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hn0]
    congr 1 <;> norm_num
  constructor
  · calc
      (D/12)*(n:ℝ)^(4/3:ℝ) = D*(n:ℝ)^2*(1/(12*(n:ℝ)^(2/3:ℝ))) := by
        rw [← hp]
        ring
      _ ≤ Y D n := mul_le_mul_of_nonneg_left hl (by positivity)
  · calc
      Y D n ≤ D*(n:ℝ)^2*(1/(2*(n:ℝ)^(2/3:ℝ))) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = (D/2)*(n:ℝ)^(4/3:ℝ) := by rw [← hp]; ring

/-- Exact threshold-neutrality weight of the normalized MS mass input:
h_n Y_n / sqrt n. -/
noncomputable def chargeWeight (D : ℝ) (n : ℕ) : ℝ :=
  resistance n*Y D n/Real.sqrt (n:ℝ)

theorem actual_neutral_charge_weight (D : ℝ) (n : ℕ) (hD : 0<D) (hn : 0<n) :
    (D/24)*(n:ℝ)^(5/6:ℝ)*Real.log ((n:ℝ)+1) ≤ chargeWeight D n ∧
    chargeWeight D n ≤ (D/2)*(n:ℝ)^(5/6:ℝ)*(1+Real.log (n:ℝ)) := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hs0 : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn0
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
  obtain ⟨hYl,hYu⟩ := Y_bounds D n hD hn
  obtain ⟨hhl,hhu⟩ := resistance_log_bounds n
  have hlog : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith)
  have hY0 : 0 ≤ Y D n := (by positivity : 0 ≤ (D/12)*(n:ℝ)^(4/3:ℝ)).trans hYl
  have hYdiv : (n:ℝ)^(4/3:ℝ)/Real.sqrt (n:ℝ) = (n:ℝ)^(5/6:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn0]
    congr 1 <;> ring
  constructor
  · calc
      (D/24)*(n:ℝ)^(5/6:ℝ)*Real.log ((n:ℝ)+1) =
        ((1/2)*Real.log ((n:ℝ)+1))*((D/12)*(n:ℝ)^(4/3:ℝ))/Real.sqrt (n:ℝ) := by
          rw [← hYdiv]; ring
      _ ≤ chargeWeight D n :=
        div_le_div_of_nonneg_right
          (mul_le_mul hhl hYl (by positivity) (resistance_nonneg n)) hs0.le
  · calc
      chargeWeight D n ≤ (1+Real.log (n:ℝ))*((D/2)*(n:ℝ)^(4/3:ℝ))/Real.sqrt (n:ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul hhu hYu hY0
          (by linarith [Real.log_nonneg hn1])) hs0.le
      _ = (D/2)*(n:ℝ)^(5/6:ℝ)*(1+Real.log (n:ℝ)) := by rw [←hYdiv]; ring

theorem actual_chargeWeight_pos (D : ℝ) (n : ℕ) (hD : 0<D) (hn : 0<n) :
    0 < chargeWeight D n := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  apply lt_of_lt_of_le _ (actual_neutral_charge_weight D n hD hn).1
  exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hn0 _))
    (Real.log_pos (by linarith))

/-- The actual finite physical target charge and one-site correction.
This is precisely the neutralization used twice in the original polynomial
common-graph approximants. -/
noncomputable def chargeY (D : ℝ) (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, chargeWeight D n*f n
noncomputable def neutralize (D : ℝ) (N M : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  f n - if n=M then chargeY D N f/chargeWeight D M else 0

/-- Exact original neutral correction at a genuine new lattice site,
with unchanged coefficients elsewhere. -/
theorem actual_remote_neutralization (D : ℝ) (N M : ℕ) (f : ℕ → ℝ)
    (hD : 0<D) (hM : N<M) (hf : ∀ n, N<n → f n=0) :
    chargeY D M (neutralize D N M f)=0 := by
  classical
  have hmem : M∈Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  have hd := actual_chargeWeight_pos D M hD (by omega)
  have hs : (Finset.Icc 1 N)⊆Finset.Icc 1 M :=
    fun i hi => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2.trans hM.le⟩
  have he : (∑ n ∈ Finset.Icc 1 M, chargeWeight D n*f n)=chargeY D N f := by
    unfold chargeY
    symm
    apply Finset.sum_subset hs
    intro i him hin
    have hi : N < i := by
      by_contra hh
      exact hin (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp him).1,by omega⟩)
    rw [hf i hi,mul_zero]
  unfold chargeY neutralize
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,he]
  have hc : (∑ n ∈ Finset.Icc 1 M,
      chargeWeight D n*(if n=M then chargeY D N f/chargeWeight D M else 0))
      = chargeY D N f := by
    rw [Finset.sum_eq_single M (fun i _ hi => by simp [hi])
      (fun h => False.elim (h hmem)),if_pos rfl]
    field_simp [hd.ne']
  rw [hc,sub_self]

/-- The physical squared ℓ² error is exactly the single correction's
squared coefficient, not a loss proportional to the total support. -/
theorem remote_neutralization_error (D : ℝ) (N M : ℕ) (f : ℕ → ℝ) :
    (∑' n : ℕ, (neutralize D N M f n-f n)^2) =
      (chargeY D N f/chargeWeight D M)^2 := by
  classical
  rw [tsum_eq_sum (s := {M}) ?_]
  · simp [neutralize]
  intro n hn
  have he : n≠M := by simpa using hn
  simp [neutralize,he]

/-- Actual quadratic Cauchy bound on the finite source threshold charge,
with the sharp physical volume growth N^{4/3} and logarithm. -/
theorem actual_threshold_charge_bound (D : ℝ) (N : ℕ) (f : ℕ → ℝ)
    (hD : 0<D) (hN : 0<N) :
    |chargeY D N f| ≤
      (D/2)*(N:ℝ)^(4/3:ℝ)*(1+Real.log (N:ℝ))*
        Real.sqrt (∑ n ∈ Finset.Icc 1 N, (f n)^2) := by
  have hN0 : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hN1 : 1≤(N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hN
  let B := (D/2)*(N:ℝ)^(5/6:ℝ)*(1+Real.log (N:ℝ))
  have hB : 0≤B := mul_nonneg (by positivity) (by linarith [Real.log_nonneg hN1])
  have hpoint : ∀ i ∈ Finset.Icc 1 N, chargeWeight D i ^2 ≤ B^2 := by
    intro i hi
    have hil := (Finset.mem_Icc.mp hi).1
    have hiu := (Finset.mem_Icc.mp hi).2
    have hi0 : 0 < i := by omega
    have hiR : 0 < (i:ℝ) := Nat.cast_pos.mpr hi0
    have hiR1 : 1 ≤ (i:ℝ) := by exact_mod_cast hil
    have hiRN : (i:ℝ)≤(N:ℝ) := by exact_mod_cast hiu
    have h := (actual_neutral_charge_weight D i hD hi0).2
    have hle : chargeWeight D i ≤ B := h.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hiR.le hiRN (by norm_num : 0≤(5/6:ℝ))) (by positivity))
        (by linarith [Real.log_le_log hiR hiRN]) (by linarith [Real.log_nonneg hiR1]) (by positivity))
    exact pow_le_pow_left₀ (actual_chargeWeight_pos D i hD hi0).le hle 2
  have hs : (∑ i ∈ Finset.Icc 1 N, chargeWeight D i ^2) ≤ (N:ℝ)*B^2 := by
    calc
      _ ≤ ∑ i ∈ Finset.Icc 1 N, B^2 := Finset.sum_le_sum hpoint
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  have hf : 0 ≤ ∑ n ∈ Finset.Icc 1 N, (f n)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N) (chargeWeight D) f
  have hsq : chargeY D N f ^2 ≤ (N:ℝ)*B^2*(∑ n ∈ Finset.Icc 1 N, (f n)^2) :=
    hcs.trans (mul_le_mul_of_nonneg_right hs hf)
  calc
    |chargeY D N f| ≤ Real.sqrt ((N:ℝ)*B^2*(∑ n ∈ Finset.Icc 1 N, (f n)^2)) :=
      Real.abs_le_sqrt hsq
    _ = Real.sqrt (N:ℝ)*B*Real.sqrt (∑ n ∈ Finset.Icc 1 N, (f n)^2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),Real.sqrt_sq hB]
    _ = _ := by
      have he : Real.sqrt (N:ℝ)*(N:ℝ)^(5/6:ℝ) = (N:ℝ)^(4/3:ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN0]
        congr 1 <;> norm_num
      dsimp [B]
      rw [show Real.sqrt (N:ℝ)*(D/2*(N:ℝ)^(5/6:ℝ)*(1+Real.log (N:ℝ))) =
        (D/2)*(Real.sqrt (N:ℝ)*(N:ℝ)^(5/6:ℝ))*(1+Real.log (N:ℝ)) by ring,he]

/-- The actual remote site M=N³ gives the N^(-7/6) physical correction
rate of the original polynomial common-graph approximation. The proof
uses the actual threshold weights and actual finite charge, not an
independent assumed approximation estimate. -/
theorem actual_neutralization_rate (D : ℝ) (N : ℕ) (f : ℕ → ℝ)
    (hD : 0<D) (hN : 2≤N) :
    |chargeY D N f / chargeWeight D (N^3)| ≤
      36*(N:ℝ)^(-7/6:ℝ)*Real.sqrt (∑ n ∈ Finset.Icc 1 N, (f n)^2) := by
  have hN2 : 2≤(N:ℝ) := by exact_mod_cast hN
  have hN0 : 0<(N:ℝ) := by linarith
  have hN1 : 1≤(N:ℝ) := by linarith
  have hNpos : 0<N := by omega
  have hMpos : 0<N^3 := pow_pos hNpos _
  have hd := actual_chargeWeight_pos D (N^3) hD hMpos
  have hl := (actual_neutral_charge_weight D (N^3) hD hMpos).1
  have hpow : (((N^3:ℕ):ℝ))^(5/6:ℝ) = (N:ℝ)^(5/2:ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le,
      show ((3:ℕ):ℝ)*(5/6)=5/2 by norm_num]
  rw [hpow,Nat.cast_pow] at hl
  have hloghalf : (1/2:ℝ)≤Real.log (N:ℝ) := by
    have hdiv : 1/(N:ℝ)≤1/2 := one_div_le_one_div_of_le (by norm_num) hN2
    have h := Real.one_sub_inv_le_log_of_pos hN0
    rw [← one_div] at h
    linarith
  have hnpow : (N:ℝ)≤(N:ℝ)^3+1 := by
    have h := one_le_pow₀ (n := 2) hN1
    have hh := mul_le_mul_of_nonneg_left h hN0.le
    nlinarith
  have hlog : 1+Real.log (N:ℝ) ≤ 3*Real.log ((N:ℝ)^3+1) := by
    linarith [Real.log_le_log hN0 hnpow]
  let F := Real.sqrt (∑ n ∈ Finset.Icc 1 N, (f n)^2)
  have hF : 0≤F := Real.sqrt_nonneg _
  have he := actual_threshold_charge_bound D N f hD hNpos
  have hK : 0≤(D/2)*(N:ℝ)^(4/3:ℝ) := by positivity
  have hpow2 : (N:ℝ)^(-7/6:ℝ)*(N:ℝ)^(5/2:ℝ) = (N:ℝ)^(4/3:ℝ) := by
    rw [←Real.rpow_add hN0]
    congr 1 <;> ring
  rw [abs_div,abs_of_pos hd]
  apply (div_le_iff₀ hd).2
  calc
    |chargeY D N f| ≤ (D/2)*(N:ℝ)^(4/3:ℝ)*(1+Real.log (N:ℝ))*F := he
    _ ≤ (D/2)*(N:ℝ)^(4/3:ℝ)*(3*Real.log ((N:ℝ)^3+1))*F :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hK) hF
    _ = (36*(N:ℝ)^(-7/6:ℝ)*F)*((D/24)*(N:ℝ)^(5/2:ℝ)*Real.log ((N:ℝ)^3+1)) := by
      calc
        _ = (3*D/2)*((N:ℝ)^(-7/6:ℝ)*(N:ℝ)^(5/2:ℝ))*Real.log ((N:ℝ)^3+1)*F := by rw [hpow2]; ring
        _ = _ := by ring
    _ ≤ (36*(N:ℝ)^(-7/6:ℝ)*F)*chargeWeight D (N^3) :=
      mul_le_mul_of_nonneg_left hl (by positivity)

#print axioms actual_threshold_charge_bound
#print axioms actual_neutralization_rate
#print axioms rootDifference_bounds
#print axioms Y_bounds
#print axioms actual_neutral_charge_weight
#print axioms actual_remote_neutralization
#print axioms remote_neutralization_error
end LQG.Phenomenology.HybridMSOriginalNeutralRepair
