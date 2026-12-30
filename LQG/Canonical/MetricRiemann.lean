import LQG.Canonical.MetricKoszul

/-! # Same curvature from holonomy curvature and upstream GR metric formulas
Resolve each covariant derivative in the moving coframe and differentiate this
resolution as a field identity. No equality of two Riemann tensors is assumed.
The C² coframe, global nondegeneracy and Cartesian torsion condition make the
calculation a statement for actual charts, not a comparison of free symbols.
-/
namespace LQG.Canonical
open Matrix
noncomputable section

private theorem deriv_sum_frame (Γ e : Form1) (c : Coord → ScalarField)
    (x : V3) (a : Coord) (he : ChartRegular e x)
    (hc : ∀ i, DifferentiableAt ℝ (c i) x) :
    covDerivative Γ (fun y => ∑ i, c i y • e i y) x a =
      ∑ i, (scalarD (c i) x a • e i x + c i x • covDerivative Γ (e i) x a) := by
  have dc (i : Coord) : HasDerivAt (fun t => c i (coordLine x a t)) (scalarD (c i) x a) 0 :=
    ((hc i).lineDifferentiableAt (v := Pi.single a 1)).hasDerivAt
  have de (i k : Coord) := (he a i k).hasDerivAt
  have dd : dCoord (fun y => ∑ i, c i y • e i y) x a =
      ∑ i, (scalarD (c i) x a • e i x + c i x • dCoord (e i) x a) := by
    funext k
    have d (i : Coord) : HasDerivAt (fun t => c i (coordLine x a t) * e i (coordLine x a t) k)
        (scalarD (c i) x a * e i x k + c i x * dCoord (e i) x a k) 0 := by
      simpa only [coordLine_zero, dCoord] using (dc i).fun_mul (de i k)
    have ds := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => d i)).deriv
    simpa only [dCoord, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] using ds
  simp only [covDerivative, dd, map_sum, map_smul, Finset.sum_add_distrib, smul_add]
  abel

private theorem frame_deriv_component (Γ e : Form1)
    (hglob : ∀ y, fiberDet (fun i => e i y) ≠ 0) (x : V3) (a b d r : Coord)
    (he : ChartRegular e x)
    (hc : ∀ k, DifferentiableAt ℝ (fun y => christoffel Γ e y k b d) x) :
    dualFrame (fun i => e i x) r ⬝ᵥ
      covDerivative Γ (fun y => covDerivative Γ (e d) y b) x a =
    scalarD (fun y => christoffel Γ e y r b d) x a +
      ∑ k, christoffel Γ e x r a k * christoffel Γ e x k b d := by
  let c : Coord → ScalarField := fun k y => christoffel Γ e y k b d
  let p : FiberForm := fun i => e i x
  have ex : (fun y => covDerivative Γ (e d) y b) = fun y => ∑ k, c k y • e k y := by
    funext y
    exact (frame_resolution (fun i => e i y) (hglob y) (covDerivative Γ (e d) y b)).symm
  rw [ex, deriv_sum_frame Γ e c x a he hc]
  simp only [dotProduct_sum, dotProduct_add, dotProduct_smul, smul_eq_mul, dual_pair _ (hglob x), Finset.sum_add_distrib]
  have one : (∑ k, scalarD (c k) x a * (if r=k then 1 else 0))=scalarD (c r) x a := by
    simp
  rw [one]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem imported_riemann (Γ e : Form1) (x : V3) (he : ∀ i, CTwo (e i))
    (hΓ : ChartRegular Γ x) (hn : ∀ y, fiberDet (fun i => e i y) ≠ 0)
    (hT : ∀ y i j, covCurl Γ e y i j=0)
    (hChr : ∀ r i j, DifferentiableAt ℝ (fun y => christoffel Γ e y r i j) x)
    (r d a b : Coord) :
    Vendor.Lightlike.riemann (triadMetric e) r d a b x = inducedRiemann Γ e x r d a b := by
  have hre : ChartRegular e x := fun i j => ctwo_regular _ (he j) x i
  have hid (i j k : Coord) :
      Vendor.Lightlike.christoffel (triadMetric e) i j k = fun y => christoffel Γ e y i j k :=
    funext fun y => imported_christoffel Γ e y he (hn y) (hT y) i j k
  have hd (i j k m : Coord) : Vendor.Lightlike.pd i (fun y => christoffel Γ e y j k m) x =
      scalarD (fun y => christoffel Γ e y j k m) x i :=
    (scalarD_fderiv _ x i (hChr _ _ _)).symm
  rw [inducedRiemann_commutator Γ e x r d a b hΓ (he d), dotProduct_sub,
    frame_deriv_component Γ e hn x a b d r hre (fun k => hChr k b d),
    frame_deriv_component Γ e hn x b a d r hre (fun k => hChr k a d)]
  simp only [Vendor.Lightlike.riemann, hid, hd, Finset.sum_sub_distrib]
  ring

theorem imported_ricciScalar (Γ e : Form1) (x : V3) (he : ∀ i, CTwo (e i))
    (hΓ : ChartRegular Γ x) (hn : ∀ y, fiberDet (fun i => e i y) ≠ 0)
    (hT : ∀ y i j, covCurl Γ e y i j=0)
    (hChr : ∀ r i j, DifferentiableAt ℝ (fun y => christoffel Γ e y r i j) x) :
    Vendor.Lightlike.scalarCurvature (triadMetric e) x=ricciScalar Γ e x := by
  let p : FiberForm := fun i => e i x
  let R := inducedRiemann Γ e x
  simp only [Vendor.Lightlike.scalarCurvature, Vendor.Lightlike.ricci, Finset.mul_sum,
    imported_riemann Γ e x he hΓ hn hT hChr]
  change (∑ d, ∑ b, ∑ a, (metricMat p)⁻¹ d b * R a d a b) =
    ∑ a, ∑ b, ∑ d, invMetric p b d * R a d a b
  simp_rw [inv_metricMat p (hn x)]
  have hi (d b : Coord) : invMetric p d b=invMetric p b d := dotProduct_comm _ _
  simp only [Fin.sum_univ_three, hi 1 0, hi 2 0, hi 2 1]
  ring

/-- Equality with the actual locally ported 3-dimensional ADM scalar, including
both its independently computed curvature and its `π`-kinetic density. -/
theorem holst_to_lightlike_ADM (Γ e K : Form1) (x : V3) (γ : ℝ)
    (he : ∀ i, CTwo (e i)) (hΓ : ChartRegular Γ x) (hK : ChartRegular K x)
    (hn : ∀ y, fiberDet (fun i => e i y) ≠ 0) (hT : ∀ y i j, covCurl Γ e y i j=0)
    (hChr : ∀ r i j, DifferentiableAt ℝ (fun y => christoffel Γ e y r i j) x)
    (hS : ∀ y a b, K a y ⬝ᵥ e b y = K b y ⬝ᵥ e a y) :
    let E := fiberFlux fun a => e a x
    scalarNumerator Γ K E x γ / fiberVolume E =
       Vendor.Lightlike.Canonical.hamiltonianDensity (triadMetric e) (pullMomentum e K) x := by
  dsimp only
  rw [holst_to_imported_kinetic Γ e K x γ hΓ (fun i j => ctwo_regular _ (he j) x i) hK
    (hn x) (hT x) hS, Vendor.Lightlike.Canonical.hamiltonianDensity,
    imported_ricciScalar Γ e x he hΓ hn hT hChr]

#print axioms imported_riemann
#print axioms holst_to_lightlike_ADM
end
end LQG.Canonical
