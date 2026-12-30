import LQG.Canonical.MetricConnection

/-! # Exact classical Holst–ADM scalar bridge in time gauge
Use Rʳ{}_{dab}=eʳ·([Dₐ,D_b] e_d), the sign convention R(X,Y)=[∇_X,∇_Y] on
coordinate vectors. Contract with the actual inverse three-metric to obtain R.
On a nondegenerate, torsion-free triad with symmetric extrinsic-curvature field,
the Lorentzian Barbero scalar becomes √q (tr(K²)−tr(K)²−R). The conventional
overall lapse/(2κ) can be restored. No background symmetry or homogeneous ansatz.
-/
namespace LQG.Canonical
open Matrix
noncomputable section

def invMetric (e : FiberForm) (a b : Coord) : ℝ := dualFrame e a ⬝ᵥ dualFrame e b

theorem dual_resolution (e : FiberForm) (he : fiberDet e ≠ 0) (b : Coord) :
    (∑ d, invMetric e b d • e d) = dualFrame e b := by
  simpa only [invMetric, dotProduct_comm (dualFrame e b) _] using frame_resolution e he (dualFrame e b)

theorem inverse_metric_checked (e : FiberForm) (he : fiberDet e ≠ 0) (a b : Coord) :
    (∑ d, invMetric e a d * (e d ⬝ᵥ e b)) = if a=b then 1 else 0 := by
  have h := congrArg (fun z : V3 => z ⬝ᵥ e b) (dual_resolution e he a)
  simpa only [sum_dotProduct, smul_dotProduct, smul_eq_mul, dual_pair e he] using h

def ricciScalar (Γ e : Form1) (x : V3) : ℝ :=
  ∑ a, ∑ b, ∑ d, invMetric (fun j => e j x) b d * inducedRiemann Γ e x a d a b

def mixedExtrinsic (e K : FiberForm) : Matrix Coord Coord ℝ :=
  Matrix.of (fun a b => dualFrame e a ⬝ᵥ K b)

private theorem dirTriple (a f b : V3) : a ⬝ᵥ f ⨯₃ b = -((a ⨯₃ b) ⬝ᵥ f) := by
  rw [dotProduct_comm (a ⨯₃ b) f, triple_product_permutation a f b, ← cross_anticomm a b,
    dotProduct_neg]

/-- Trace the four-index Riemann tensor with q^{bd}; the sign follows from the order of
the commutator and cross-product orientation. -/
theorem ricciScalar_contract (Γ e : Form1) (x : V3) (he : fiberDet (fun i => e i x) ≠ 0) :
    ricciScalar Γ e x =
      -((fiberDet (fun i => e i x))⁻¹)^2 *
        triadContract (fiberFlux fun i => e i x) (curvature Γ x) := by
  let p : FiberForm := fun i => e i x
  let F := curvature Γ x
  have sumd (a b : Coord) : (∑ d, invMetric p b d * inducedRiemann Γ e x a d a b) =
      dualFrame p a ⬝ᵥ (F a b ⨯₃ dualFrame p b) := by
    calc
      _ = dualFrame p a ⬝ᵥ (F a b ⨯₃ ∑ d, invMetric p b d • p d) := by
        simp only [map_sum, map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul, inducedRiemann, p, F]
      _ = _ := by rw [dual_resolution p he b]
  have pair (a b : Coord) : dualFrame p a ⬝ᵥ (F a b ⨯₃ dualFrame p b) =
      -((fiberDet p)⁻¹)^2 * ((fiberFlux p a ⨯₃ fiberFlux p b) ⬝ᵥ F a b) := by
    rw [dirTriple]
    simp only [dualFrame, map_smul, LinearMap.smul_apply, smul_dotProduct, smul_eq_mul]
    ring
  change (∑ a, ∑ b, ∑ d, invMetric p b d * inducedRiemann Γ e x a d a b) =
    -((fiberDet p)⁻¹)^2 * triadContract (fiberFlux p) F
  simp only [sumd, pair, triadContract, Finset.mul_sum]

theorem kineticTrace_scale (c : ℝ) (E K : FiberForm) :
    kineticTrace (fun a => c • E a) K = c^2 * kineticTrace E K := by
  simp only [kineticTrace, Fin.sum_univ_three, smul_dotProduct, smul_eq_mul]
  ring

private theorem kinetic_coframe (e K : FiberForm) (he : fiberDet e ≠ 0) :
    kineticTrace (fiberFlux e) K = (fiberDet e)^2 *
    ((mixedExtrinsic e K).trace^2 - ((mixedExtrinsic e K)*(mixedExtrinsic e K)).trace) := by
  have h : fiberFlux e = fun a => fiberDet e • dualFrame e a := by
    funext a; simp [dualFrame, smul_smul, he]
  rw [h, kineticTrace_scale, kineticTrace_matrix]; rfl

theorem scalar_ADM (Γ e K : Form1) (x : V3) (γ : ℝ)
    (hΓ : ChartRegular Γ x) (he : ChartRegular e x) (hK : ChartRegular K x)
    (hdet : fiberDet (fun a => e a x) ≠ 0) (hT : ∀ a b, covCurl Γ e x a b = 0)
    (hS : ∀ y a b, K a y ⬝ᵥ e b y = K b y ⬝ᵥ e a y) :
    let E := fiberFlux (fun a => e a x)
    let X := mixedExtrinsic (fun a => e a x) (fun a => K a x)
    scalarNumerator Γ K E x γ / fiberVolume E =
      fiberVolume E * ((X*X).trace - X.trace^2 - ricciScalar Γ e x) := by
  let p : FiberForm := fun a => e a x
  let F := curvature Γ x
  let X := mixedExtrinsic p (fun a => K a x)
  have hS' := scalar_on_Gauss Γ e K x γ hΓ he hK hT hS
  have hR := ricciScalar_contract Γ e x hdet
  have hX := kinetic_coframe p (fun a => K a x) hdet
  change (scalarNumerator Γ K (fiberFlux p) x γ) / fiberVolume (fiberFlux p) =
    fiberVolume (fiberFlux p) * ((X*X).trace-X.trace^2-ricciScalar Γ e x)
  rw [hS', hX, volume_cofactor, hR]
  change (triadContract (fiberFlux p) F - fiberDet p ^ 2 * (X.trace^2-(X*X).trace)) /
    |fiberDet p| = |fiberDet p| *
    ((X*X).trace - X.trace^2 - -((fiberDet p)⁻¹)^2 * triadContract (fiberFlux p) F)
  have h0 : |fiberDet p| ≠ 0 := abs_ne_zero.mpr hdet
  have hd : fiberDet p ≠ 0 := hdet
  field_simp [hd, h0]
  rw [sq_abs]
  field_simp [hd] <;> ring

#print axioms inverse_metric_checked
#print axioms ricciScalar_contract
#print axioms scalar_ADM
end
end LQG.Canonical
