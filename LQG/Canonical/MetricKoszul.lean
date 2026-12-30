import LQG.Canonical.LegendreADM

/-! # Coordinate Levi–Civita connection shared with the upstream GR library
The reciprocal-triad inverse matrix is identified with Mathlib's actual nonsingular
matrix inverse. Cartan torsion plus metric compatibility yields the lower Koszul
formula. Hence the imported metric-only Christoffels agree with the independently
constructed time-gauge spin-connection symbols.
-/
namespace LQG.Canonical
open Matrix
noncomputable section

theorem inv_metricMat (p : FiberForm) (hp : fiberDet p ≠ 0) (i j : Coord) :
    (metricMat p)⁻¹ i j = invMetric p i j := by
  let B : M3 := Matrix.of (invMetric p)
  have h : B * metricMat p = 1 := by
    ext k l
    simpa only [B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, metricMat_apply]
      using inverse_metric_checked p hp k l
  have hu : IsUnit (metricMat p).det := by rw [det_metricMat]; exact (pow_ne_zero _ hp).isUnit
  have h' : B = (metricMat p)⁻¹ := calc
    _ = B * metricMat p * (metricMat p)⁻¹ :=
      (Matrix.mul_nonsing_inv_cancel_right _ _ hu).symm
    _ = _ := by rw [h,Matrix.one_mul]
  exact (congrFun (congrFun h' i) j).symm

theorem triadMetric_regular (e : Form1) (he : ∀ b, CTwo (e b)) (i j : Coord) :
    Differentiable ℝ (fun y => triadMetric e y i j) := by
  change Differentiable ℝ (fun y => ∑ r, e i y r*e j y r)
  exact Differentiable.fun_sum (fun r _ => ((he i r).differentiable (by norm_num)).fun_mul
    ((he j r).differentiable (by norm_num)))

theorem metric_lower_koszul (Γ e : Form1) (x : V3) (he : ∀ i, CTwo (e i))
    (hT : ∀ a b, covCurl Γ e x a b=0) (l a b : Coord) :
    Vendor.Lightlike.pd a (fun y => triadMetric e y l b) x +
    Vendor.Lightlike.pd b (fun y => triadMetric e y l a) x -
    Vendor.Lightlike.pd l (fun y => triadMetric e y a b) x =
      2*(e l x ⬝ᵥ covDerivative Γ (e b) x a) := by
  have hpd (i j k : Coord) : Vendor.Lightlike.pd i (fun y => triadMetric e y j k) x =
      (covDerivative Γ (e j) x i ⬝ᵥ e k x) + (e j x ⬝ᵥ covDerivative Γ (e k) x i) := by
    calc
      _ = scalarD (fun y => triadMetric e y j k) x i :=
        (scalarD_fderiv _ x i (triadMetric_regular e he j k x)).symm
      _ = _ := (hasDerivAlong_dot Γ (e j) (e k) x i
        (ctwo_regular _ (he j) x i) (ctwo_regular _ (he k) x i)).deriv
  have hs (i j : Coord) : covDerivative Γ (e j) x i = covDerivative Γ (e i) x j :=
    sub_eq_zero.mp (hT i j)
  rw [hpd, hpd, hpd, hs a l, hs b l, hs b a, dotProduct_comm (covDerivative Γ (e b) x l)]
  ring

theorem imported_christoffel (Γ e : Form1) (x : V3) (he : ∀ i, CTwo (e i))
    (hp : fiberDet (fun i => e i x) ≠ 0) (hT : ∀ i j, covCurl Γ e x i j=0)
    (i a b : Coord) :
    Vendor.Lightlike.christoffel (triadMetric e) i a b x = christoffel Γ e x i a b := by
  let p : FiberForm := fun i => e i x
  let v := covDerivative Γ (e b) x a
  have hv := congrArg (fun z : V3 => z ⬝ᵥ v) (dual_resolution p hp i)
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul] at hv
  unfold Vendor.Lightlike.christoffel
  simp_rw [metric_lower_koszul Γ e x he hT]
  change 1/2 * (∑ l, (metricMat p)⁻¹ i l * (2*(p l ⬝ᵥ v)))=dualFrame p i ⬝ᵥ v
  simp_rw [inv_metricMat p hp]
  simp only [Fin.sum_univ_three] at hv ⊢
  linarith

#print axioms inv_metricMat
#print axioms imported_christoffel
end
end LQG.Canonical
