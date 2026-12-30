import LQG.Phenomenology.DecemberBasinBarrier

/-! # Existence and uniqueness of a matter density on each low-shear phase slice
Instead of declaring a de Sitter root and integrating an unspecified
trajectory, solve the actual constrained radial problem for each B and
each conserved trace-free charge direction. The scaled unknown s≥0 is
the square root of the normalized massless scalar density. Existence
and uniqueness here do not posit the existence of a complete ODE curve.
-/
namespace LQG.Phenomenology.December2026

open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann
noncomputable section

def residual (M : Model) (B a b d s : ℝ) := Wline M B a b d s - s^2
def stiffnessGap (M : Model) (a b d : ℝ) := 2-Lr M.γ*(a^2+b^2+d^2)

theorem residual_diff (M : Model) (B a b d : ℝ) : Differentiable ℝ (residual M B a b d) :=
  (line_differentiable M B a b d).sub (differentiable_id.pow 2)

theorem radial_slope (M : Model) (hg : M.γ=19/80) (B a b d : ℝ) (hsum : a+b+d=0)
    {s : ℝ} (hs : 0<s) :
    deriv (residual M B a b d) s ≤ -stiffnessGap M a b d*s := by
  have hh := hamiltonian_uniform_radial M hg B (s*a) (s*b) (s*d) (by
    linear_combination s*hsum)
  change deriv (Wline M B (s*a) (s*b) (s*d)) 1≤_ at hh
  rw [radial_scale] at hh
  have hx : deriv (Wline M B a b d) s ≤ Lr M.γ*(a^2+b^2+d^2)*s := by
    apply le_of_mul_le_mul_right _ hs
    calc
      _ ≤ _ := hh
      _ = _ := by ring
  have hd := (((line_differentiable M B a b d s).hasDerivAt).sub ((hasDerivAt_id s).pow 2)).deriv
  change deriv (residual M B a b d) s = _ at hd
  rw [hd];simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  unfold stiffnessGap;linarith

theorem residual_quadratic_bound (M : Model) (hg : M.γ=19/80)
    (B a b d : ℝ) (hsum : a+b+d=0) (s : ℝ) :
    residual M B a b d s ≤ W M B B B - (stiffnessGap M a b d/2)*s^2 := by
  have h := integrated_hamiltonian_bound M hg B (s*a) (s*b) (s*d) (by linear_combination s*hsum)
  unfold residual Wline stiffnessGap
  linarith

theorem radial_strictAnti (M : Model) (hg : M.γ=19/80) (B a b d : ℝ) (hsum : a+b+d=0)
    (hgap : 0<stiffnessGap M a b d) :
    StrictAntiOn (residual M B a b d) (Set.Ici 0) := by
  intro x hx y _ hxy
  let f:=residual M B a b d
  have hdiff : Differentiable ℝ f := residual_diff M B a b d
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f hxy hdiff.continuous.continuousOn hdiff.differentiableOn
  have ht0 : 0<t := (show 0≤x from hx).trans_lt ht.1
  have h1 := radial_slope M hg B a b d hsum ht0
  change deriv f t≤_ at h1
  rw [he] at h1
  have h2 : (f y-f x)/(y-x)<0 := h1.trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hgap) ht0)
  have h3 := (div_lt_iff₀ (sub_pos.mpr hxy)).mp h2
  linarith

/-- The sign of the isotropic potential tests the existence of a positive
scalar-density solution on a given B slice. For positive values this
solution is unique and has a quantitative upper bound. -/
theorem unique_positive_shell (M : Model) (hg : M.γ=19/80) (B a b d : ℝ) (hsum : a+b+d=0)
    (hgap : 0<stiffnessGap M a b d) (hiso : 0<W M B B B) :
    ∃! s : ℝ, 0<s ∧ Wline M B a b d s=s^2 := by
  let f:=residual M B a b d
  let w:=W M B B B
  let gap:=stiffnessGap M a b d
  let R:=Real.sqrt (2*(w+1)/gap)
  have hw : 0<w:=hiso
  have hd : 0<gap:=hgap
  have hR : 0<R := by unfold R;positivity
  have hsR : R^2=2*(w+1)/gap := Real.sq_sqrt (by positivity)
  have h0 : f 0=w := by simp [f,w,residual,Wline]
  have h1 := residual_quadratic_bound M hg B a b d hsum R
  change f R≤w-gap/2*R^2 at h1
  have hRneg : f R<0 := by
    rw [hsR,show gap/2*(2*(w+1)/gap)=w+1 by field_simp [hd.ne']] at h1
    linarith
  have hc := (residual_diff M B a b d).continuous
  obtain ⟨s,hs,hf⟩ := intermediate_value_Icc' hR.le hc.continuousOn
      (show (0:ℝ)∈Set.Icc (f R) (f 0) from ⟨hRneg.le,h0 ▸ hw.le⟩)
  change f s=0 at hf
  have hs0 : 0<s := lt_of_le_of_ne hs.1 (by rintro rfl;linarith)
  have he : Wline M B a b d s=s^2 := sub_eq_zero.mp hf
  refine ⟨s,⟨hs0,he⟩,?_⟩
  intro v hv
  exact (radial_strictAnti M hg B a b d hsum hgap).injOn hv.1.le hs0.le
    (show f v=f s by rw [hf]; exact sub_eq_zero.mpr hv.2)

theorem positive_shell_forces_Wpos (M : Model) (hg : M.γ=19/80) (B a b d : ℝ)
    (hsum : a+b+d=0) (hgap : 0<stiffnessGap M a b d) {s : ℝ} (hs : 0<s)
    (h : Wline M B a b d s=s^2) : 0<W M B B B ∧
      s^2≤2*W M B B B/stiffnessGap M a b d := by
  have hb := residual_quadratic_bound M hg B a b d hsum s
  simp only [residual,h,sub_self] at hb
  constructor
  · nlinarith [mul_pos hgap (sq_pos_of_pos hs)]
  · apply (le_div_iff₀ hgap).mpr
    linarith

end
end LQG.Phenomenology.December2026

#print axioms LQG.Phenomenology.December2026.unique_positive_shell
