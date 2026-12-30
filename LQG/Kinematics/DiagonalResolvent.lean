import LQG.Kinematics.DiagonalFluxDomain
/-! Uniform exclusion of continuous as well as point spectrum: real
diagonal generators have a bounded everywhere-defined inverse after a
shift separated from all their mode weights. -/
noncomputable section
namespace LQG.Kinematics.Diagonal
open scoped InnerProductSpace
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
theorem solve_shift (z : ℂ) (δ : ℝ) (hδ : 0<δ) (sep : ∀ i, δ ≤ ‖(w i:ℂ)-z‖) (v : H) :
    ∃ x : (op b w).domain, op b w x - z • x.val = v ∧ ‖x.val‖ ≤ δ⁻¹*‖v‖ ∧
      ∀ u : (op b w).domain, op b w u - z • u.val = v → u=x := by
  let q (i : ι) := b.repr v i / ((w i : ℂ)-z)
  have hn (i : ι) : (w i:ℂ)-z ≠ 0 := norm_pos_iff.mp (hδ.trans_le (sep i))
  have bound (i : ι) : ‖q i‖ ≤ δ⁻¹*‖b.repr v i‖ := by
    dsimp only [q]; rw [norm_div,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (sep i)) (norm_nonneg _)
  let a : lp (fun _ : ι => ℂ) 2 := ⟨q,((b.repr v).memℓp'.norm.const_mul δ⁻¹).mono bound⟩
  let u := b.repr.symm a
  have coeff (i : ι) : inner ℂ (b i) u = q i := by
    rw [← b.repr_apply_apply]; change b.repr (b.repr.symm a) i = _
    rw [b.repr.apply_symm_apply]; rfl
  have sol : Matches b w u (v+z • u) := by
    intro i
    rw [inner_add_right,inner_smul_right,coeff,← b.repr_apply_apply]
    unfold q
    field_simp [hn i]; ring
  let x : (op b w).domain := ⟨u,⟨_,sol⟩⟩
  have he : op b w x = v+z • u := unique b w (coefficients b w x) sol
  refine ⟨x,by change op b w x - z • u = v; rw [he,add_sub_cancel_right],?_,?_⟩
  · have hnorm : ‖a‖ ≤ ‖(δ⁻¹ : ℝ) • b.repr v‖ := by
      apply lp.norm_mono (by norm_num)
      intro i
      change ‖q i‖ ≤ ‖(δ⁻¹:ℝ) • (b.repr v i)‖
      simpa [norm_smul,abs_of_pos (inv_pos.mpr hδ),abs_of_pos hδ] using bound i
    simpa [x,u,norm_smul,abs_of_pos (inv_pos.mpr hδ),abs_of_pos hδ] using hnorm
  · intro t ht
    apply Subtype.ext; apply b.repr.injective; ext i
    rw [b.repr_apply_apply,b.repr_apply_apply]
    change inner ℂ (b i) (t:H) = inner ℂ (b i) u
    rw [coeff]; dsimp only [q]; rw [eq_div_iff (hn i),b.repr_apply_apply]
    have hs := congrArg (fun p : H => inner ℂ (b i) p) ht
    simp only [inner_sub_right,inner_smul_right,coefficients b w t i] at hs
    linear_combination hs

#print axioms solve_shift
end LQG.Kinematics.Diagonal
