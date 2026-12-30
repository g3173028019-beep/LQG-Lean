import LQG.SpinFoam.MelonMatchedSector
import LQG.SpinFoam.MelonPowerCounting
import LQG.SpinFoam.MelonReducedAbel

/-! A global estimate for the original two-vertex physical spin sum:
the quartic denominator is exact before integration, but the *integrated*
sum is already bounded by a lower power. In the equal cutoff K this
bounds the full absolute sum by C(K+1)^20, rather than (K+1)^24. At
unequal fugacities the same estimate holds with the selected opposite
faces carrying only linear rather than cubic moment weights. The
exponents are upper estimates and need not equal the divergence degree. -/
namespace LQG.SpinFoam.Melon
open Complex Filter MeasureTheory Finset
noncomputable section

def firstOpp : Internal := ⟨⟨(0,1),by decide⟩,by decide⟩
def secondOpp : Internal := ⟨⟨(2,3),by decide⟩,by decide⟩
def oppositeFaces : Finset Internal := {firstOpp,secondOpp}
lemma opposite_disjoint : Magnetic.apart firstOpp.val secondOpp.val := by
  unfold Magnetic.apart firstOpp secondOpp;decide
lemma count_exponents :
    Fintype.card Internal + ∑ i : Internal, BulkCounting.degree oppositeFaces i = 20 := by
  decide

lemma matching_point (γ : ℝ) (b : External→ℕ) (A B : Boundary) (ca cb : ℕ) (n : Spins) :
    ‖pairTerm γ b A B ca cb n‖ ≤ matchingConstant b *
      ∏ i : Internal, ((n i:ℝ)+1)^BulkCounting.degree oppositeFaces i := by
  simpa only [dim,matchedDegree,BulkCounting.degree,oppositeFaces] using
    matched_sector γ b A B ca cb n _ _ opposite_disjoint

lemma constant_nonnegative (b : External→ℕ) : 0 ≤ matchingConstant b := by
  unfold matchingConstant extDims
  exact mul_nonneg (prod_nonneg fun _ _ => (dim_pos _).le) (sq_nonneg _)

def bulkBox (K : ℕ) : Finset Spins := Fintype.piFinset (fun _ : Internal => range (K+1))

theorem global_cutoff_bound (γ : ℝ) (b : External→ℕ) (A B : Boundary)
    (ca cb K : ℕ) :
    (∑ n ∈ bulkBox K, ‖pairTerm γ b A B ca cb n‖) ≤
      matchingConstant b * ((K:ℝ)+1)^20 := by
  calc _ ≤ ∑ n ∈ bulkBox K, matchingConstant b *
       ∏ i : Internal, ((n i:ℝ)+1)^BulkCounting.degree oppositeFaces i :=
          sum_le_sum fun n _ => matching_point γ b A B ca cb n
       _ = matchingConstant b * ∑ n ∈ bulkBox K,
          ∏ i : Internal, ((n i:ℝ)+1)^BulkCounting.degree oppositeFaces i := by rw [mul_sum]
       _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (constant_nonnegative b)
          simpa only [bulkBox,count_exponents] using BulkCounting.cutoff_bound oppositeFaces K

def multiDamp (q : Internal→ℝ) (n : Spins) : ℂ := ∏ i, (q i:ℂ)^n i

lemma multi_damp_norm (q : Internal→ℝ) (h0 : ∀i,0≤q i) (n : Spins) :
    ‖multiDamp q n‖ = ∏ i, (q i)^n i := by
  simp only [multiDamp,norm_prod,norm_pow,norm_real,Real.norm_of_nonneg (h0 _)]

def anisotropicMajorant (q : Internal→ℝ) (n : Spins) : ℝ :=
  ∏ i, ((n i:ℝ)+1)^BulkCounting.degree oppositeFaces i * (q i)^n i

lemma anisotropic_bound (q : Internal→ℝ) (h0 : ∀i,0≤q i)
    (γ : ℝ) (b : External→ℕ) (A B : Boundary) (ca cb : ℕ) (n : Spins) :
    ‖multiDamp q n * pairTerm γ b A B ca cb n‖ ≤
      matchingConstant b * anisotropicMajorant q n := by
  rw [norm_mul,multi_damp_norm q h0,anisotropicMajorant,prod_mul_distrib]
  calc _ ≤ (∏ i, (q i)^n i) * (matchingConstant b *
       ∏ i : Internal, ((n i:ℝ)+1)^BulkCounting.degree oppositeFaces i) :=
      mul_le_mul_of_nonneg_left (matching_point γ b A B ca cb n)
        (prod_nonneg fun i _ => pow_nonneg (h0 i) _)
       _ = _ := by ring

theorem anisotropic_summable (q : Internal→ℝ) (h0 : ∀i,0≤q i)
    (h1 : ∀i,q i<1) (γ : ℝ) (b : External→ℕ) (A B : Boundary) (ca cb : ℕ) :
    Summable (fun n : Spins => ‖multiDamp q n * pairTerm γ b A B ca cb n‖) := by
  have qs (i : Internal) : ‖q i‖<1 := by rw [Real.norm_of_nonneg (h0 i)];exact h1 i
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) (anisotropic_bound q h0 ..)
    ((BulkCounting.product_series oppositeFaces q qs).summable.mul_left (matchingConstant b))

theorem anisotropic_abel_bound (q : Internal→ℝ) (h0 : ∀i,0≤q i)
    (h1 : ∀i,q i<1) (γ : ℝ) (b : External→ℕ) (A B : Boundary) (ca cb : ℕ) :
    (∑' n : Spins, ‖multiDamp q n * pairTerm γ b A B ca cb n‖) ≤
      matchingConstant b * ∏ i : Internal, BulkCounting.kernel (q i) (decide (i∈oppositeFaces)) := by
  have qs (i : Internal) : ‖q i‖<1 := by rw [Real.norm_of_nonneg (h0 i)];exact h1 i
  have H := (BulkCounting.product_series oppositeFaces q qs).mul_left (matchingConstant b)
  rw [← H.tsum_eq]
  exact (anisotropic_summable q h0 h1 γ b A B ca cb).tsum_le_tsum
    (anisotropic_bound q h0 γ b A B ca cb) H.summable

#print axioms global_cutoff_bound
#print axioms anisotropic_abel_bound
end
end LQG.SpinFoam.Melon
