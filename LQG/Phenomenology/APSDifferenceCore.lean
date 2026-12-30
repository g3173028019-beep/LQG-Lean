import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# The original improved-dynamics APS difference expression
APS, gr-qc/0607039v2, eqs. (32), (34), (35), (64). The positive operator Θ
has the opposite sign to the scalar-clock second derivative. This leaf keeps
the true inverse-volume weight and conductances. Cutoff windows are used
only to prove the exact Green identity on compactly supported Dirichlet
vectors. This is not an essential-self-adjointness or spectral-completeness proof.
-/
namespace LQG.Phenomenology.APS

open scoped BigOperators ComplexConjugate
noncomputable section

/-- k denotes APS's dimensionless positive normalization K, not curvature. -/
def weight (k v : ℝ) : ℝ :=
  (3/2 : ℝ)^3*k*|v| * |(|v+1| ^ (1/3 : ℝ)) - (|v-1| ^ (1/3 : ℝ))|^3

def coeff (k G v : ℝ) : ℝ :=
  (3*Real.pi*k*G/8) * |v+2| * abs (|v+1| - |v+3|)

theorem weight_pos {k v : ℝ} (hk : 0 < k) (hv : v ≠ 0) : 0 < weight k v := by
  have hab : |v+1| ≠ |v-1| := by
    intro h
    have hsq := congrArg (fun x : ℝ => x^2) h
    simp only [sq_abs] at hsq
    apply hv
    nlinarith
  have hrpow : (|v+1| ^ (1/3 : ℝ)) ≠ (|v-1| ^ (1/3 : ℝ)) :=
    fun h => hab ((Real.rpow_left_inj (abs_nonneg _) (abs_nonneg _) (by norm_num : (1/3:ℝ) ≠ 0)).mp h)
  have hu := abs_pos.mpr (sub_ne_zero.mpr hrpow)
  have hv' := abs_pos.mpr hv
  unfold weight
  positivity

@[simp] theorem weight_zero (k : ℝ) : weight k 0 = 0 := by simp [weight]

theorem coeff_nonneg {k G : ℝ} (hk : 0 ≤ k) (hG : 0 ≤ G) (v : ℝ) : 0 ≤ coeff k G v := by
  unfold coeff
  positivity

theorem coeff_pos {k G v : ℝ} (hk : 0 < k) (hG : 0 < G) (hv : v ≠ -2) :
    0 < coeff k G v := by
  have hab : |v+1| ≠ |v+3| := by
    intro h
    have hsq := congrArg (fun x : ℝ => x^2) h
    simp only [sq_abs] at hsq
    apply hv
    nlinarith
  have h1 := abs_pos.mpr (sub_ne_zero.mpr hab)
  have h2 : 0 < |v+2| := abs_pos.mpr (by intro he; apply hv; linarith)
  unfold coeff
  positivity

@[simp] theorem split_link (k G : ℝ) : coeff k G (-2) = 0 := by norm_num [coeff]

/-- The vertex weight at zero vanishes, but the two adjacent conductances need
not. Thus one must not divide the zero-volume constraint by B(0). -/
theorem zero_vertex_links {k G : ℝ} (hk : 0 < k) (hG : 0 < G) :
    weight k 0 = 0 ∧ 0 < coeff k G 0 ∧ 0 < coeff k G (-4) :=
  ⟨weight_zero k, coeff_pos hk hG (by norm_num), coeff_pos hk hG (by norm_num)⟩

def site (v0 : ℝ) (j : ℕ) : ℝ := v0 + 4*(j : ℝ)
def conductance (k G v0 : ℝ) (j : ℕ) : ℝ := coeff k G (site v0 j)

@[simp] theorem site_succ (v0 : ℝ) (j : ℕ) : site v0 (j+1) = site v0 j + 4 := by
  simp [site]; ring

/-- At site j+1, neighbors j and j+2 are exactly v−4 and v+4. -/
def weightedNode (k G v0 : ℝ) (g : ℕ → ℂ) (j : ℕ) : ℂ :=
  (conductance k G v0 j : ℂ) * (g (j+1) - g j) -
  (conductance k G v0 (j+1) : ℂ) * (g (j+2) - g (j+1))

def thetaAt (k G v0 : ℝ) (g : ℕ → ℂ) (j : ℕ) : ℂ :=
  (weight k (site v0 (j+1)) : ℂ)⁻¹ * weightedNode k G v0 g j

theorem weighted_theta {k G v0 : ℝ} (hk : 0 < k)
    (g : ℕ → ℂ) (j : ℕ) (hv : site v0 (j+1) ≠ 0) :
    (weight k (site v0 (j+1)) : ℂ) * thetaAt k G v0 g j =
      weightedNode k G v0 g j := by
  unfold thetaAt
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (weight_pos hk hv).ne'), one_mul]

def edgeForm (k G v0 : ℝ) (f g : ℕ → ℂ) (j : ℕ) : ℂ :=
  (conductance k G v0 j : ℂ) *
    (conj (f (j+1) - f j) * (g (j+1) - g j))

def boundaryFlux (k G v0 : ℝ) (f g : ℕ → ℂ) (j : ℕ) : ℂ :=
  (conductance k G v0 j : ℂ) * conj (f j) * (g (j+1) - g j)

/-- Discrete Green identity, with both endpoint currents kept rather than discarded. -/
theorem green_with_boundary (k G v0 : ℝ) (f g : ℕ → ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range N, conj (f (j+1)) * weightedNode k G v0 g j) =
    (∑ j ∈ Finset.range N, edgeForm k G v0 f g j) +
      boundaryFlux k G v0 f g 0 - boundaryFlux k G v0 f g N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    unfold weightedNode edgeForm boundaryFlux
    rw [map_sub]
    ring

theorem green_dirichlet (k G v0 : ℝ) (f g : ℕ → ℂ) (N : ℕ)
    (hl : f 0 = 0) (hr : f (N+1) = 0) :
    (∑ j ∈ Finset.range N, conj (f (j+1)) * weightedNode k G v0 g j) =
      ∑ j ∈ Finset.range (N+1), edgeForm k G v0 f g j := by
  rw [green_with_boundary, Finset.sum_range_succ]
  simp only [boundaryFlux, edgeForm, hl, hr, map_zero, zero_sub, map_neg]
  ring

theorem weighted_quadratic_form {k G v0 : ℝ} (hk : 0 < k) (f : ℕ → ℂ) (N : ℕ)
    (hv : ∀ j ∈ Finset.range N, site v0 (j+1) ≠ 0) (hl : f 0 = 0) (hr : f (N+1) = 0) :
    (∑ j ∈ Finset.range N, conj (f (j+1)) *
      ((weight k (site v0 (j+1)) : ℂ) * thetaAt k G v0 f j)) =
    ((∑ j ∈ Finset.range (N+1), conductance k G v0 j * ‖f (j+1) - f j‖ ^ 2 : ℝ) : ℂ) := by
  calc
    _ = ∑ j ∈ Finset.range N, conj (f (j+1)) * weightedNode k G v0 f j := by
      apply Finset.sum_congr rfl; intro j hj; rw [weighted_theta hk f j (hv j hj)]
    _ = ∑ j ∈ Finset.range (N+1), edgeForm k G v0 f f j := green_dirichlet k G v0 f f N hl hr
    _ = _ := by
      push_cast
      apply Finset.sum_congr rfl
      intro j _
      unfold edgeForm
      rw [Complex.conj_mul']

/-- Nonnegativity is for the actual B-weighted inner product, not unweighted ℓ². -/
theorem positive_dirichlet_core {k G v0 : ℝ} (hk : 0 < k) (hG : 0 < G) (f : ℕ → ℂ)
    (N : ℕ) (hv : ∀ j ∈ Finset.range N, site v0 (j+1) ≠ 0)
    (hl : f 0 = 0) (hr : f (N+1) = 0) :
    0 ≤ (∑ j ∈ Finset.range N, conj (f (j+1)) *
      ((weight k (site v0 (j+1)) : ℂ) * thetaAt k G v0 f j)).re := by
  rw [weighted_quadratic_form hk f N hv hl hr, Complex.ofReal_re]
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (coeff_nonneg hk.le hG.le _) (sq_nonneg _)

end
end LQG.Phenomenology.APS

#print axioms LQG.Phenomenology.APS.positive_dirichlet_core
