import LQG.Canonical.CurvatureCommutator
import LQG.Canonical.ScalarGaussReduction

/-! # The induced spatial metric connection
Construct the reciprocal coframe and prove resolution of the identity rather than presuming
orthogonality of a general chart. The connection built from DΓe is metric-compatible;
it is torsion-free when Γ solves Cartan. Its curvature on each coframe field is the actual
[Dₐ,D_b] commutator, not a new freely specified Ricci tensor. -/
namespace LQG.Canonical
open Matrix
noncomputable section

def dualFrame (e : FiberForm) (a : Coord) : V3 := (fiberDet e)⁻¹ • fiberFlux e a

/-- Polynomial resolution with the volume factor: holds even for degenerate e. -/
theorem adjugate_resolution (e : FiberForm) (u : V3) :
    (∑ a, (u ⬝ᵥ fiberFlux e a) • e a) = fiberDet e • u := by
  have h := cross_cross_eq_smul_sub_smul' (e 0 ⨯₃ e 1) (e 2) u
  rw [cross_cross_eq_smul_sub_smul (e 0) (e 1) (e 2 ⨯₃ u)] at h
  rw [← triple_product_permutation u (e 0) (e 2),
      ← triple_product_permutation u (e 1) (e 2),
      ← cross_anticomm (e 2) (e 0), dotProduct_neg, neg_smul,
      dotProduct_comm (e 0 ⨯₃ e 1) u,
      triple_product_permutation (e 2) (e 0) (e 1)] at h
  simp only [Fin.sum_univ_three, fiberFlux, cons_val, fiberDet]
  linear_combination (norm := abel) -h

theorem frame_resolution (e : FiberForm) (he : fiberDet e ≠ 0) (u : V3) :
    (∑ a, (dualFrame e a ⬝ᵥ u) • e a) = u := by
  simp only [dualFrame, smul_dotProduct, smul_eq_mul, dotProduct_comm (fiberFlux e _) u,
    mul_smul]
  rw [← Finset.smul_sum, adjugate_resolution, smul_smul, inv_mul_cancel₀ he, one_smul]

theorem dual_pair (e : FiberForm) (he : fiberDet e ≠ 0) (a b : Coord) :
    dualFrame e a ⬝ᵥ e b = if a = b then 1 else 0 := by
  simp only [dualFrame, smul_dotProduct, smul_eq_mul, dotProduct_comm (fiberFlux e a) (e b)]
  have h₀ := triple_product_permutation (e 0) (e 1) (e 2)
  have h₂ := triple_product_permutation (e 2) (e 0) (e 1)
  fin_cases a <;> fin_cases b <;> norm_num [fiberFlux] <;>
    first | exact inv_mul_cancel₀ he
          | simpa only [fiberDet, ← h₀] using inv_mul_cancel₀ he
          | simpa only [fiberDet, h₂] using inv_mul_cancel₀ he

def spatialMetric (e : Form1) (a b : Coord) : ScalarField := fun y => e a y ⬝ᵥ e b y

def christoffel (Γ e : Form1) (x : V3) (r a b : Coord) : ℝ :=
  dualFrame (fun j => e j x) r ⬝ᵥ covDerivative Γ (e b) x a

theorem christoffel_symmetric (Γ e : Form1) (x : V3) (hT : ∀ a b, covCurl Γ e x a b = 0)
    (r a b : Coord) : christoffel Γ e x r a b = christoffel Γ e x r b a := by
  change _ ⬝ᵥ covDerivative Γ (e b) x a = _ ⬝ᵥ covDerivative Γ (e a) x b
  rw [sub_eq_zero.mp (hT a b)]

theorem christoffel_metric (Γ e : Form1) (x : V3) (he : ChartRegular e x)
    (hdet : fiberDet (fun i => e i x) ≠ 0) (a b c : Coord) :
    scalarD (spatialMetric e b c) x a =
      ∑ r, (christoffel Γ e x r a b * spatialMetric e r c x +
        christoffel Γ e x r a c * spatialMetric e b r x) := by
  have hd := (hasDerivAlong_dot Γ (e b) (e c) x a (he a b) (he a c)).deriv
  have hr (b : Coord) : (∑ r, christoffel Γ e x r a b • e r x) = covDerivative Γ (e b) x a :=
    frame_resolution (fun j => e j x) hdet _
  calc
    scalarD (spatialMetric e b c) x a =
        (covDerivative Γ (e b) x a ⬝ᵥ e c x) + (e b x ⬝ᵥ covDerivative Γ (e c) x a) := hd
    _ = (∑ r, christoffel Γ e x r a b • e r x) ⬝ᵥ e c x +
        (e b x ⬝ᵥ ∑ r, christoffel Γ e x r a c • e r x) := by rw [hr b, hr c]
    _ = _ := by simp [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, spatialMetric, Finset.sum_add_distrib]

def inducedRiemann (Γ e : Form1) (x : V3) (r d a b : Coord) : ℝ :=
  dualFrame (fun j => e j x) r ⬝ᵥ (curvature Γ x a b ⨯₃ e d x)

theorem inducedRiemann_commutator (Γ e : Form1) (x : V3) (r d a b : Coord)
    (hΓ : ChartRegular Γ x) (he : CTwo (e d)) :
    inducedRiemann Γ e x r d a b =
      dualFrame (fun j => e j x) r ⬝ᵥ
       (covDerivative Γ (fun y => covDerivative Γ (e d) y b) x a -
        covDerivative Γ (fun y => covDerivative Γ (e d) y a) x b) := by
  rw [covDerivative_commutator Γ (e d) x a b hΓ he]; rfl

#print axioms frame_resolution
#print axioms christoffel_metric
#print axioms inducedRiemann_commutator
end
end LQG.Canonical
