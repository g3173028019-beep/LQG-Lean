import LQG.Canonical.MetricRiemann

/-! # Regularity and physical symmetry of the ADM data produced by Holst
No separately postulated differentiability of the Christoffels: it follows from
ordinary C² coframe, a differentiable spin connection, and nonzero coframe determinant.
Independently, the actual π tensor density is symmetric on the Gauss surface.
-/
namespace LQG.Canonical
open Matrix
noncomputable section

def componentDiff (f : Field) (x : V3) : Prop := ∀ i, DifferentiableAt ℝ (fun y => f y i) x

private theorem diff_dot {f g : Field} {x : V3} (hf : componentDiff f x) (hg : componentDiff g x) :
    DifferentiableAt ℝ (fun y => f y ⬝ᵥ g y) x :=
  DifferentiableAt.fun_sum fun i _ => (hf i).fun_mul (hg i)

private theorem diff_cross {f g : Field} {x : V3} (hf : componentDiff f x) (hg : componentDiff g x) :
    componentDiff (fun y => f y ⨯₃ g y) x := by
  intro i
  have h (a b : Coord) := ((hf a).fun_mul (hg b)).fun_sub ((hf b).fun_mul (hg a))
  fin_cases i
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

private theorem diff_partial (u : ScalarField) (hu : ContDiff ℝ 2 u) (a : Coord) :
    Differentiable ℝ (fun y => scalarD u y a) := by
  have d₁ := hu.differentiable (by norm_num)
  have d₂ := (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  simp_rw [fun y => scalarD_fderiv u y a (d₁ y)]
  exact d₂.clm_apply (differentiable_const _)

theorem diff_christoffel (Γ e : Form1) (x : V3) (he : ∀ i, CTwo (e i))
    (hΓ : ∀ a, componentDiff (Γ a) x) (hn : fiberDet (fun i => e i x) ≠ 0) (r a b : Coord) :
    DifferentiableAt ℝ (fun y => christoffel Γ e y r a b) x := by
  have he' (i : Coord) : componentDiff (e i) x := fun j => (he i j).differentiable (by norm_num) x
  have detD : DifferentiableAt ℝ (fun y => fiberDet (fun i => e i y)) x :=
    diff_dot (he' 0) (diff_cross (he' 1) (he' 2))
  have fluxD (i : Coord) : componentDiff (fun y => fiberFlux (fun j => e j y) i) x := by
    fin_cases i
    · exact diff_cross (he' 1) (he' 2)
    · exact diff_cross (he' 2) (he' 0)
    · exact diff_cross (he' 0) (he' 1)
  have dualD : componentDiff (fun y => dualFrame (fun j => e j y) r) x := fun j =>
    (detD.inv hn).fun_mul (fluxD r j)
  have covD : componentDiff (fun y => covDerivative Γ (e b) y a) x := fun j =>
    (diff_partial (fun y => e b y j) (he b j) a x).fun_add (diff_cross (hΓ a) (he' b) j)
  exact diff_dot dualD covD

theorem holst_smooth_ADM (Γ e K : Form1) (x : V3) (γ : ℝ)
    (he : ∀ i, CTwo (e i)) (hΓ : ∀ a, componentDiff (Γ a) x)
    (hK : ChartRegular K x) (hn : ∀ y, fiberDet (fun i => e i y) ≠ 0)
    (hT : ∀ y i j, covCurl Γ e y i j=0)
    (hS : ∀ y a b, K a y ⬝ᵥ e b y = K b y ⬝ᵥ e a y) :
    let E := fiberFlux fun a => e a x
    scalarNumerator Γ K E x γ / fiberVolume E =
       Vendor.Lightlike.Canonical.hamiltonianDensity (triadMetric e) (pullMomentum e K) x :=
  holst_to_lightlike_ADM Γ e K x γ he
    (fun i j k => (hΓ j k).lineDifferentiableAt (v := Pi.single i 1))
    hK hn hT (diff_christoffel Γ e x he hΓ (hn x)) hS

private theorem coframe_lowered_X (p K : FiberForm) (hn : fiberDet p ≠ 0) (i j : Coord) :
    (metricMat p * mixedExtrinsic p K) i j=p i ⬝ᵥ K j := by
  have hv := congrArg (fun v : V3 => p i ⬝ᵥ v) (frame_resolution p hn (K j))
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul] at hv
  rw [Matrix.mul_apply]
  simpa only [metricMat_apply, mixedExtrinsic, Matrix.of_apply, mul_comm ((p i) ⬝ᵥ p _) _] using hv

theorem legendre_momentum_symmetric (p K : FiberForm) (hn : fiberDet p ≠ 0)
    (hS : ∀ a b, K a ⬝ᵥ p b = K b ⬝ᵥ p a) :
    (legendrePi (metricMat p) (mixedExtrinsic p K)).transpose =
      legendrePi (metricMat p) (mixedExtrinsic p K) := by
  let q := metricMat p
  let Z := mixedExtrinsic p K
  let P := legendrePi q Z
  have hq : q.transpose=q := by dsimp [q,metricMat]; simp
  have hz : (q*Z).transpose=q*Z := by
    ext i j
    simp only [Matrix.transpose_apply, q, Z, coframe_lowered_X p K hn]
    rw [dotProduct_comm (p j), dotProduct_comm (p i), hS]
  have hu : IsUnit q.det := by dsimp [q]; rw [det_metricMat]; exact (pow_ne_zero _ hn).isUnit
  have hp : q*(P*q)=Real.sqrt q.det • (q*Z-Z.trace • q) := by
    rw [show P*q = _ from legendre_lower q Z hu, Matrix.mul_smul, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.mul_one]
  have hs : (q*(P*q)).transpose=q*(P*q) := by
    rw [hp]; simp [Matrix.transpose_sub, hq, hz]
  rw [Matrix.transpose_mul,Matrix.transpose_mul,hq,Matrix.mul_assoc] at hs
  have h₁ := congrArg (fun A : M3 => q⁻¹*A) hs
  simp only [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.one_mul] at h₁
  have h₂ := congrArg (fun A : M3 => A*q⁻¹) h₁
  simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one] using h₂

#print axioms holst_smooth_ADM
#print axioms legendre_momentum_symmetric
end
end LQG.Canonical
