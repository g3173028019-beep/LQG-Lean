import LQG.Phenomenology.GowdyOriginalHoppingRepair
import LQG.Phenomenology.GowdyOriginalFockBasisRepair
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Original scheme-A Carleman deficiency proof, with the actual source
hopping and adaptive hopping specialized at the end. The adaptive
conjugate is scalar in each actual occupation; both nonreal defect
recurrences vanish on l². The block statement retains the original
symmetric onsite Hilbert row pairing. -/
namespace LQG.Phenomenology.GowdyOriginalJacobiDeficiencyRepair
open scoped InnerProductSpace BigOperators ENNReal
open Filter
set_option maxHeartbeats 500000
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

section Flux
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma im_inner_real_mul (a : ℝ) (u v : H) :
    (⟪u,(a:ℂ) • v⟫_ℂ).im = a*(⟪u,v⟫_ℂ).im := by
  rw [inner_smul_right, Complex.mul_im]
  simp
lemma im_inner_nonreal (η : ℝ) (u : H) :
    (⟪u,((η:ℂ)*Complex.I) • u⟫_ℂ).im = η*‖u‖^2 := by
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, pow_two]
  simp [RCLike.ofReal_eq_complex_ofReal, Complex.mul_im, Complex.mul_re, pow_two]

noncomputable def flux (a : ℕ → ℝ) (u : ℕ → H) (n : ℕ) : ℝ :=
  a n * (⟪u n,u (n+1)⟫_ℂ).im

/-- The actual imaginary row identities telescope on every finite prefix.
The vector onsite row need not commute with any other operator; only its
actual quadratic pairing is real. -/
theorem original_flux_identity (a : ℕ → ℝ) (u v : ℕ → H) (η : ℝ)
    (hD : ∀ n, (⟪u n,v n⟫_ℂ).im=0)
    (h0 : (a 0 : ℂ) • u 1+v 0 = ((η:ℂ)*Complex.I) • u 0)
    (hrow : ∀ n : ℕ, (a (n+1):ℂ) • u (n+2)+(a n:ℂ) • u n+v (n+1) =
      ((η:ℂ)*Complex.I) • u (n+1)) :
    ∀ n : ℕ, η*(∑ k ∈ Finset.range (n+1), ‖u k‖^2) = flux a u n := by
  have hzero := congrArg (fun z : H => (⟪u 0,z⟫_ℂ).im) h0
  simp only [inner_add_right, Complex.add_im, im_inner_real_mul, im_inner_nonreal, hD, add_zero] at hzero
  have hs : ∀ n : ℕ, flux a u (n+1)-flux a u n = η*‖u (n+1)‖^2 := by
    intro n
    have h := congrArg (fun z : H => (⟪u (n+1),z⟫_ℂ).im) (hrow n)
    simp only [inner_add_right, Complex.add_im, im_inner_real_mul, im_inner_nonreal, hD, add_zero] at h
    have hrev : (⟪u (n+1),u n⟫_ℂ).im = -(⟪u n,u (n+1)⟫_ℂ).im := by
      exact inner_im_symm (𝕜 := ℂ) (u (n+1)) (u n)
    rw [hrev] at h
    unfold flux
    nlinarith
  intro n
  induction n with
  | zero => simpa [flux] using hzero.symm
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    linarith [hs n]

/-- Genuine mixed Hilbert flux norm estimate, including the actual
neighboring pair. -/
theorem flux_norm_bound (a : ℕ → ℝ) (u : ℕ → H) (n : ℕ) (ha : 0 ≤ a n) :
    |flux a u n| ≤ (a n/2)*(‖u n‖^2+‖u (n+1)‖^2) := by
  rw [flux, abs_mul, abs_of_nonneg ha]
  have hi : |(⟪u n,u (n+1)⟫_ℂ).im| ≤ ‖u n‖*‖u (n+1)‖ :=
    (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
  calc
    a n*|(⟪u n,u (n+1)⟫_ℂ).im| ≤ a n*(‖u n‖*‖u (n+1)‖) :=
      mul_le_mul_of_nonneg_left hi ha
    _ ≤ a n*((‖u n‖^2+‖u (n+1)‖^2)/2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖u n‖-‖u (n+1)‖)]) ha
    _ = _ := by ring

/-- Real harmonic-series contradiction on the actual nonreal defect
recurrence. This is the infinite Hilbert argument (not just its telescoping
algebra or the Carleman condition as a final assumed theorem). -/
theorem carleman_row_zero (a : ℕ → ℝ) (u v : ℕ → H) (η C : ℝ)
    (hη : η ≠ 0) (hC : 0 < C)
    (ha : ∀ n : ℕ, 0 ≤ a n ∧ a n ≤ C*((n:ℝ)+1))
    (hu : Summable (fun n : ℕ => ‖u n‖^2))
    (hD : ∀ n, (⟪u n,v n⟫_ℂ).im=0)
    (h0 : (a 0 : ℂ) • u 1+v 0 = ((η:ℂ)*Complex.I) • u 0)
    (hrow : ∀ n : ℕ, (a (n+1):ℂ) • u (n+2)+(a n:ℂ) • u n+v (n+1) =
      ((η:ℂ)*Complex.I) • u (n+1)) :
    ∀ k, u k=0 := by
  intro k
  by_contra hnon
  let M := |η| * ‖u k‖^2
  have hM : 0 < M := mul_pos (abs_pos.mpr hη) (sq_pos_of_pos (norm_pos_iff.mpr hnon))
  have hflux := original_flux_identity a u v η hD h0 hrow
  have hadj : Summable (fun n : ℕ => ‖u n‖^2+‖u (n+1)‖^2) :=
    hu.add ((summable_nat_add_iff 1).mpr hu)
  have hdom := hadj.mul_left (C/(2*M))
  have hcomp : ∀ᶠ n : ℕ in atTop, ‖1/((n:ℝ)+1)‖ ≤ (C/(2*M))*(‖u n‖^2+‖u (n+1)‖^2) := by
    filter_upwards [eventually_ge_atTop k] with n hn
    have hmass : ‖u k‖^2 ≤ ∑ i ∈ Finset.range (n+1), ‖u i‖^2 :=
      Finset.single_le_sum (f := fun i : ℕ => ‖u i‖^2) (fun i _ => sq_nonneg _) (show k ∈ Finset.range (n+1) from Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    have hsum : 0 ≤ ∑ i ∈ Finset.range (n+1), ‖u i‖^2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hMflux : M ≤ |flux a u n| := by
      rw [← hflux n, abs_mul, abs_of_nonneg hsum]
      exact mul_le_mul_of_nonneg_left hmass (abs_nonneg _)
    have hmass2 : M ≤ (C*((n:ℝ)+1)/2)*(‖u n‖^2+‖u (n+1)‖^2) :=
      (hMflux.trans (flux_norm_bound a u n (ha n).1)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (ha n).2 (by norm_num))
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hn0 : 0 < (n:ℝ)+1 := by positivity
    have hA : (2*M)/(C*((n:ℝ)+1)) ≤ ‖u n‖^2+‖u (n+1)‖^2 := by
      apply (div_le_iff₀ (mul_pos hC hn0)).2
      nlinarith
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc
      1/((n:ℝ)+1) = (C/(2*M))*((2*M)/(C*((n:ℝ)+1))) := by
        field_simp [hC.ne',hM.ne',hn0.ne']
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)
  have hH : Summable (fun n : ℕ => 1/((n:ℝ)+1)) := hdom.of_norm_bounded_eventually_nat hcomp
  apply Real.not_summable_natCast_inv
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add,Nat.cast_one,one_div] using hH
end Flux

open GowdyOriginalHoppingRepair
open GowdyOriginalTriadTailRepair (x)
open GowdyOriginalFockRepair (Fock)

/-- Apply the preceding proof to the actual scheme-A hopping, not an
independent growth hypothesis. The onsite symmetry condition is the
ordinary real quadratic pairing on its genuine tested row. -/
theorem schemeA_original_block_defect_zero (κ ε η : ℝ) (u v : ℕ → Fock)
    (hκ : 0 < κ) (hε : 0 < ε) (hε' : ε ≤ 2) (hη : η≠0)
    (hu : Summable (fun n : ℕ => ‖u n‖^2))
    (hD : ∀ n, (⟪u n,v n⟫_ℂ).im=0)
    (h0 : (hop κ ε 0 : ℂ) • u 1+v 0 = ((η:ℂ)*Complex.I) • u 0)
    (hrow : ∀ n : ℕ, (hop κ ε (n+1):ℂ) • u (n+2)+(hop κ ε n:ℂ) • u n+v (n+1) =
      ((η:ℂ)*Complex.I) • u (n+1)) : ∀ k, u k=0 := by
  obtain ⟨C,hC,hCbound⟩ := original_hop_linear κ ε hκ hε hε'
  exact carleman_row_zero (hop κ ε) u v η C hη hC
    (fun n => ⟨(hop_positive κ ε n hκ hε).le,hCbound n⟩) hu hD h0 hrow

/-- The actual adaptive conjugate has no nonzero square-summable nonreal
defect sequence in any occupation channel. After the original nearest
neighbor phase gauge these are precisely its real positive hopping rows;
there is no onsite row to assume. -/
theorem adaptive_original_scalar_defect_zero (κ ε E η : ℝ) (u : ℕ → ℂ)
    (hκ : 0 < κ) (hε : 0 < ε) (hε' : ε ≤ 2) (hE : 0 ≤ E) (hη : η≠0)
    (hu : Summable (fun n : ℕ => ‖u n‖^2))
    (h0 : (adaptiveHop κ ε E 0 : ℂ)*u 1 = ((η:ℂ)*Complex.I)*u 0)
    (hrow : ∀ n : ℕ, (adaptiveHop κ ε E (n+1):ℂ)*u (n+2)+(adaptiveHop κ ε E n:ℂ)*u n =
      ((η:ℂ)*Complex.I)*u (n+1)) : ∀ k, u k=0 := by
  obtain ⟨C,hC,hCb⟩ := adaptive_hop_linear κ ε hκ hε hε'
  apply carleman_row_zero (adaptiveHop κ ε E) u (fun _ => 0) η C hη hC
    (fun n => ⟨(hCb E hE n).1.le,(hCb E hE n).2⟩) hu
  · intro n
    simp
  · simpa using h0
  · intro n
    simpa using hrow n

#print axioms original_flux_identity
#print axioms carleman_row_zero
#print axioms schemeA_original_block_defect_zero
#print axioms adaptive_original_scalar_defect_zero
end LQG.Phenomenology.GowdyOriginalJacobiDeficiencyRepair
