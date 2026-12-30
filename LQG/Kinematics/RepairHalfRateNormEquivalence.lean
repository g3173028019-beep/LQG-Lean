import LQG.Kinematics.RepairHilbertHalfRateDomain

/-! Exact norm equivalence on the original instantaneous first-rate form
domain. The comparison is proved on actual Hilbert vectors in the inverse
domains, using dense range and the inner-product inequality. Together with
the exact range-domain equality it is the mathematical input for the
original cumulative proper-time integrability criterion. No dynamics or
domain invariance is assumed. -/
noncomputable section
namespace LQG.Kinematics.HilbertGraphInverse
open scoped InnerProductSpace LinearPMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem dense_range (C : H →L[ℂ] H) (hC : Symmetric C)
    (hCi : Function.Injective C) : DenseRange C := by
  change Dense (Set.range C)
  have he : Set.range C = ((inverseOp C).domain : Set H) := by
    ext x; exact (inverse_domain C x).symm
  rw [he]; exact inverse_dense C hCi hC

/-- If C u = D v, the dense range of C and the primal norm estimate imply
the reverse norm estimate for the actual inverse preimages. -/
theorem inverse_preimage_norm (C D : H →L[ℂ] H)
    (hC : Symmetric C) (hCi : Function.Injective C) (hD : Symmetric D)
    (a : ℝ) (ha : 0 ≤ a) (hb : ∀ t : H, ‖D t‖ ≤ a*‖C t‖)
    (u v : H) (heq : C u = D v) : ‖u‖ ≤ a*‖v‖ := by
  have hrow (t : H) : ‖inner ℂ u (C t)‖ ≤ (a*‖v‖)*‖C t‖ := by
    rw [← hC u t,heq,hD v t]
    calc
      _ ≤ ‖v‖*‖D t‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖*(a*‖C t‖) := mul_le_mul_of_nonneg_left (hb t) (norm_nonneg _)
      _ = _ := by ring
  have hall : ‖inner ℂ u u‖ ≤ (a*‖v‖)*‖u‖ :=
    (dense_range C hC hCi).induction_on (p := fun w : H => ‖inner ℂ u w‖ ≤ (a*‖v‖)*‖w‖) u
      (isClosed_le ((continuous_const.inner continuous_id).norm)
        (continuous_const.mul continuous_norm)) hrow
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hall
  by_cases hu : u = 0
  · rw [hu,norm_zero]; exact mul_nonneg ha (norm_nonneg _)
  · apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hu)
    simpa only [pow_two] using hall

theorem bounded_half_comparisons (C K : H →L[ℂ] H) (hC : Symmetric C)
    (hK : Symmetric K) (m M : ℝ) (hm : 0 < m) (hM : 0 ≤ M)
    (hKm : ∀ x : H, m*‖x‖^2 ≤ (inner ℂ x (K x)).re)
    (hKM : ∀ x : H, (inner ℂ x (K x)).re ≤ M*‖x‖^2) (x : H) :
    ‖half C K x‖ ≤ Real.sqrt M*‖C x‖ ∧
    ‖C x‖ ≤ (Real.sqrt m)⁻¹*‖half C K x‖ := by
  have hJ := sandwich_nonneg C K hC hK m hm.le hKm
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt hM,half_norm_sq C K hJ]
    exact (sandwich_bounds C K hC m M hKm hKM x).2
  · have hx : Real.sqrt m*‖C x‖ ≤ ‖half C K x‖ := by
      apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
      rw [mul_pow,Real.sq_sqrt hm.le,half_norm_sq C K hJ]
      exact (sandwich_bounds C K hC m M hKm hKM x).1
    calc
      ‖C x‖ = (Real.sqrt m)⁻¹*(Real.sqrt m*‖C x‖) := by
        rw [← mul_assoc,inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hm)),one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr (Real.sqrt_nonneg _))

theorem halfRate_inverse_norms (C K : H →L[ℂ] H) (hC : Symmetric C)
    (hCi : Function.Injective C) (hK : Symmetric K)
    (m M : ℝ) (hm : 0 < m) (hM : 0 ≤ M)
    (hKm : ∀ x : H, m*‖x‖^2 ≤ (inner ℂ x (K x)).re)
    (hKM : ∀ x : H, (inner ℂ x (K x)).re ≤ M*‖x‖^2)
    (x : (halfRate C K).domain) (u : (inverseOp C).domain)
    (heq : (x:H) = (u:H)) :
    ‖inverseOp C u‖ ≤ Real.sqrt M*‖halfRate C K x‖ ∧
    ‖halfRate C K x‖ ≤ (Real.sqrt m)⁻¹*‖inverseOp C u‖ := by
  have hJ := sandwich_nonneg C K hC hK m hm.le hKm
  have hI := sandwich_injective C K hCi (injective_of_coercive K m hm hKm)
  have hPi := half_injective C K hJ hI
  have same : C (inverseOp C u) = half C K (halfRate C K x) :=
    (inverse_spec C hCi u).trans (heq.symm.trans (inverse_spec (half C K) hPi x).symm)
  have h1 (t:H) := (bounded_half_comparisons C K hC hK m M hm hM hKm hKM t).1
  have h2 (t:H) := (bounded_half_comparisons C K hC hK m M hm hM hKm hKM t).2
  exact ⟨inverse_preimage_norm C (half C K) hC hCi (half_symmetric C K)
      (Real.sqrt M) (Real.sqrt_nonneg _) h1 _ _ same,
    inverse_preimage_norm (half C K) C (half_symmetric C K) hPi hC
      (Real.sqrt m)⁻¹ (inv_nonneg.mpr (Real.sqrt_nonneg _)) h2 _ _ same.symm⟩

#print axioms inverse_preimage_norm
#print axioms halfRate_inverse_norms
end LQG.Kinematics.HilbertGraphInverse
