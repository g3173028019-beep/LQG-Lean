import LQG.Canonical.CandySpinorPoisson

/-! # Nested canonical brackets of the candy Hamiltonian
Couplings are fixed and may be complex. Both areas are actual spinor polynomials, and
their second Hamiltonian derivatives are independently obtained by applying the same
Darboux bracket twice. This stage precedes geometric input from boundary closure. -/
namespace LQG.Canonical.Candy.Spinor
open MvPolynomial ComplexConjugate
noncomputable section

theorem W_flip (p q : P) : W q p = - W p q := by
  unfold W wterm
  ring

theorem W_self (p : P) : W p p = 0 := by
  unfold W wterm
  ring

theorem W_addL (p q r : P) : W (p+q) r = W p r + W q r := by
  simp only [W, wterm, map_add]
  ring

theorem W_addR (p q r : P) : W p (q+r) = W p q + W p r := by
  simp only [W, wterm, map_add]
  ring

theorem W_CmulL (a : ℂ) (p q : P) : W (C a*p) q = C a*W p q := by
  simp only [W, wterm, pderiv_C_mul]; ring

theorem W_CmulR (a : ℂ) (p q : P) : W p (C a*q) = C a*W p q := by
  simp only [W, wterm, pderiv_C_mul]; ring

theorem iterated_bracket (p q : P) : bracket (bracket p q) q = -W (W p q) q := by
  have hi : (C (-Complex.I) : P) * C (-Complex.I) = -1 := by
    rw [← map_mul]; simp
  simp only [bracket, W_CmulL, ← mul_assoc, hi, neg_one_mul]

def H (α β : ℂ) : P := C α*E + C (conj α)*Eb + C β*F + C (conj β)*Fb

theorem total_rate (α β : ℂ) : W total2 (H α β) = C (-2*β)*F + C (2*conj β)*Fb := by
  obtain ⟨h1,h2,h3,h4⟩ := total_weights
  simp only [H, W_addR, W_CmulR, h1, h2, h3, h4, map_mul, map_neg, map_ofNat]
  ring

theorem diff_rate (α β : ℂ) : W diff2 (H α β) = C (2*α)*E + C (-2*conj α)*Eb := by
  obtain ⟨h1,h2,h3,h4⟩ := diff_weights
  simp only [H, W_addR, W_CmulR, h1, h2, h3, h4, map_mul, map_neg, map_ofNat]
  ring

theorem total_accel (α β : ℂ) : bracket (bracket total2 (H α β)) (H α β) =
    C (4*β*conj β) * W F Fb := by
  rw [iterated_bracket, total_rate]
  have fE := W_flip E F; have fEb := W_flip Eb F
  have fbE := W_flip E Fb; have fbEb := W_flip Eb Fb
  simp only [H, W_addL, W_CmulL, W_addR, W_CmulR, W_self, fE, fEb, fbE, fbEb,
    channels_EF, channels_EbF, channels_EFb, channels_EbFb, W_flip F Fb]
  simp only [map_mul, map_ofNat, map_neg]
  ring

theorem diff_accel (α β : ℂ) : bracket (bracket diff2 (H α β)) (H α β) =
    C (-4*α*conj α) * W E Eb := by
  rw [iterated_bracket, diff_rate]
  simp only [H, W_addL, W_CmulL, W_addR, W_CmulR, W_self, channels_EF, channels_EbF,
    channels_EFb, channels_EbFb, W_flip E Eb]
  simp only [map_mul, map_ofNat, map_neg]
  ring

#print axioms total_accel
#print axioms diff_accel
end
end LQG.Canonical.Candy.Spinor
