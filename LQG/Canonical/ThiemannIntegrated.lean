import LQG.Canonical.ThiemannTrace

/-! # Smeared classical Hamiltonian–volume identity with integral justified
For integrable coefficients the exact quadratic path integrates coefficient by
coefficient. The derivative is taken *after* the spatial integral; nothing here
assumes formal differentiation under an unbounded integral. The lapse is a
fixed external scalar field (constant 1 is permitted when integrability holds).
-/
namespace LQG.Canonical
open MeasureTheory
noncomputable section

def smearedEuclid (μ : Measure V3) (κ : ℝ) (N : ScalarField) (e A : Form1) :=
  ∫ y, N y*euclidDensity κ e A y ∂μ

theorem smeared_volume_path (μ : Measure V3) (κ γ : ℝ) (N : ScalarField)
    (Γ e K : Form1) (hκ : κ≠0) (hD : ∀ y, 0 < fiberDet (fun i => e i y))
    (hT : ∀ x i j, covCurl Γ e x i j=0) (he : ∀ x, ChartRegular e x)
    (hΓ : ∀ x, ChartRegular Γ x) (hK : ∀ x, ChartRegular K x)
    (h₀ : Integrable (fun y => N y*euclidDensity κ e (connection Γ K γ) y) μ)
    (h₁ : Integrable (fun y => N y*traceK e K y) μ)
    (h₂ : Integrable (fun y => N y*quadEuclid κ e e y) μ) (t : ℝ) :
    smearedEuclid μ κ N e (connection (connection Γ K γ) (volFlow κ γ e) t) =
      smearedEuclid μ κ N e (connection Γ K γ) +
      (t*γ^2)*(∫ y, N y*traceK e K y ∂μ) +
      (t^2*(κ*γ/2)^2)*(∫ y, N y*quadEuclid κ e e y ∂μ) := by
  let f₀ := fun y => N y*euclidDensity κ e (connection Γ K γ) y
  let f₁ := fun y => N y*traceK e K y
  let f₂ := fun y => N y*quadEuclid κ e e y
  let a := t*γ^2
  let b := t^2*(κ*γ/2)^2
  have hp (y : V3) : N y*euclidDensity κ e (connection (connection Γ K γ) (volFlow κ γ e) t) y =
      (f₀ y+a*f₁ y)+b*f₂ y := by
    rw [euclid_volume_polynomial κ γ t Γ e K y hκ hD (hT y) (he y) (hΓ y) (hK y)]
    dsimp [f₀,f₁,f₂,a,b]; ring
  unfold smearedEuclid
  simp_rw [hp]
  have hA : Integrable (fun y => a*f₁ y) μ := h₁.const_mul a
  have hB : Integrable (fun y => b*f₂ y) μ := h₂.const_mul b
  have hf : Integrable f₀ μ := h₀
  have h01 : Integrable (fun y => f₀ y+a*f₁ y) μ := hf.add hA
  rw [integral_add h01 hB, integral_add hf hA,
    integral_const_mul,integral_const_mul]

/-- Here {H_E[N],V} is evaluated as a genuine directional derivative of an
integrated functional along the already differentiated volume Hamiltonian
vector field. Because the volume has no A-dependence there is no second term. -/
theorem smeared_Hamiltonian_volume (μ : Measure V3) (κ γ : ℝ) (N : ScalarField)
    (Γ e K : Form1) (hκ : κ≠0) (hD : ∀ y, 0 < fiberDet (fun i => e i y))
    (hT : ∀ x i j, covCurl Γ e x i j=0) (he : ∀ x, ChartRegular e x)
    (hΓ : ∀ x, ChartRegular Γ x) (hK : ∀ x, ChartRegular K x)
    (h₀ : Integrable (fun y => N y*euclidDensity κ e (connection Γ K γ) y) μ)
    (h₁ : Integrable (fun y => N y*traceK e K y) μ)
    (h₂ : Integrable (fun y => N y*quadEuclid κ e e y) μ) :
    HasDerivAt
      (fun t => smearedEuclid μ κ N e (connection (connection Γ K γ) (volFlow κ γ e) t))
      (γ^2*(∫ y, N y*traceK e K y ∂μ)) 0 := by
  simp_rw [smeared_volume_path μ κ γ N Γ e K hκ hD hT he hΓ hK h₀ h₁ h₂]
  let I₁ := ∫ y, N y*traceK e K y ∂μ
  let I₂ := ∫ y, N y*quadEuclid κ e e y ∂μ
  have hd := ((hasDerivAt_const (0:ℝ) (smearedEuclid μ κ N e (connection Γ K γ))).fun_add
    (((hasDerivAt_id' (0:ℝ)).mul_const (γ^2)).mul_const I₁)).fun_add
    (((hasDerivAt_pow 2 (0:ℝ)).mul_const ((κ*γ/2)^2)).mul_const I₂)
  simpa [I₁,I₂] using hd

#print axioms smeared_Hamiltonian_volume
end
end LQG.Canonical
