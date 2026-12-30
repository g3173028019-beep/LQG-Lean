import LQG.Canonical.UpstreamMetricADM
import LQG.Canonical.ScalarADM

/-! # Legendre map from the time-gauge coframe into Lightlike's ADM density
The imported upstream expression uses the contravariant momentum density π, not
the mixed curvature X. Construct π=√q (X−tr(X)1)q^{-1}; the symmetrized DeWitt
trace on π equals precisely the kinetic energy of the local Holst scalar.
-/
namespace LQG.Canonical
open Matrix
noncomputable section

abbrev M3 := Matrix Coord Coord ℝ

def frameRows (e : FiberForm) : M3 := Matrix.of fun i j => e i j

def metricMat (e : FiberForm) : M3 := frameRows e * (frameRows e).transpose

theorem metricMat_apply (e : FiberForm) (a b : Coord) :
    metricMat e a b=e a ⬝ᵥ e b := rfl

theorem det_metricMat (e : FiberForm) : (metricMat e).det=(fiberDet e)^2 := by
  have h : (frameRows e).det=fiberDet e := by
    have hrow : frameRows e = ![e 0,e 1,e 2] := by ext i j; fin_cases i <;> rfl
    rw [hrow]
    exact (triple_product_eq_det (e 0) (e 1) (e 2)).symm
  simp [metricMat, Matrix.det_mul, h, pow_two]

def triadMetric (e : Form1) : Vendor.Lightlike.Canonical.TensorField 3 :=
  fun x => metricMat fun a => e a x

def legendrePi (q X : M3) : M3 :=
  Real.sqrt q.det • ((X - X.trace • (1 : M3))*q⁻¹)

theorem legendre_lower (q X : M3) (hq : IsUnit q.det) :
    legendrePi q X * q = Real.sqrt q.det • (X-X.trace • (1:M3)) := by
  simp only [legendrePi, Matrix.smul_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hq, Matrix.mul_one]

theorem trace_deWitt (X : M3) :
    let B := X - X.trace • (1:M3)
    (B*B).trace - (1/2)*B.trace^2 = (X*X).trace - X.trace^2 := by
  simp [sub_mul, mul_sub, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  ring

private theorem swap_trace_square (q p : M3) :
    (q*p*q*p).trace=((p*q)*(p*q)).trace := by
  calc
    _ = (q*(p*q*p)).trace := by simp [Matrix.mul_assoc]
    _ = ((p*q*p)*q).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp [Matrix.mul_assoc]

/-- The trace of π is −2√q tr K, not the kinematical trace of K. -/
theorem legendre_trace (q X : M3) (hq : IsUnit q.det) :
    (q * legendrePi q X).trace = -2 * Real.sqrt q.det * X.trace := by
  rw [Matrix.trace_mul_comm, legendre_lower q X hq]
  simp [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]; ring

/-- Evaluate exactly the *imported* `kineticDensity`, not an assumed equivalent
expression, on the induced metric and the Legendre-conjugate tensor density. -/
theorem imported_kinetic (g : Vendor.Lightlike.Canonical.TensorField 3)
    (X : V3 → M3) (x : V3) (hpos : 0 < (g x).det) :
    Vendor.Lightlike.Canonical.kineticDensity g (fun y => legendrePi (g y) (X y)) x =
      Real.sqrt (g x).det * ((X x * X x).trace - (X x).trace^2) := by
  let q := g x
  let v := Real.sqrt q.det
  let Z := X x
  let p := legendrePi q Z
  let B := Z - Z.trace • (1:M3)
  have hv : 0 < v := Real.sqrt_pos.mpr hpos
  have hpq : p*q = v • B := legendre_lower q Z hpos.ne'.isUnit
  change ((q*p*q*p).trace - (1 / ((3:ℝ)-1))*(q*p).trace^2)/v =
     v*((Z*Z).trace-Z.trace^2)
  rw [swap_trace_square q p, Matrix.trace_mul_comm q p, hpq,
     Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
  have hh : (B*B).trace-1/2*B.trace^2=(Z*Z).trace-Z.trace^2 := trace_deWitt Z
  simp only [smul_eq_mul]
  norm_num
  rw [div_eq_iff hv.ne']
  linear_combination (norm := ring) v^2 * hh

def pullMomentum (e K : Form1) : Vendor.Lightlike.Canonical.TensorField 3 :=
  fun x => legendrePi (triadMetric e x) (mixedExtrinsic (fun a => e a x) (fun a => K a x))

/-- Relates the imported ADM kinetic density to the independent Holst Hamiltonian;
curvature here is still the separately derived coframe R; equality to the
imported metric-only Riemann scalar is a separate geometric bridge. -/
theorem holst_to_imported_kinetic (Γ e K : Form1) (x : V3) (γ : ℝ)
    (hΓ : ChartRegular Γ x) (he : ChartRegular e x) (hK : ChartRegular K x)
    (hdet : fiberDet (fun a => e a x) ≠ 0) (hT : ∀ a b, covCurl Γ e x a b = 0)
    (hS : ∀ y a b, K a y ⬝ᵥ e b y = K b y ⬝ᵥ e a y) :
    let E := fiberFlux fun a => e a x
    scalarNumerator Γ K E x γ / fiberVolume E =
      Vendor.Lightlike.Canonical.kineticDensity (triadMetric e) (pullMomentum e K) x -
       Real.sqrt (triadMetric e x).det * ricciScalar Γ e x := by
  let X : V3 → M3 := fun y => mixedExtrinsic (fun a => e a y) (fun a => K a y)
  have hq : 0 < (triadMetric e x).det := by
    rw [triadMetric,det_metricMat]; exact sq_pos_of_ne_zero hdet
  have eqv : Real.sqrt (triadMetric e x).det = fiberVolume (fiberFlux fun a => e a x) := by
    rw [triadMetric,det_metricMat, Real.sqrt_sq_eq_abs, volume_cofactor]
  dsimp only
  rw [scalar_ADM Γ e K x γ hΓ he hK hdet hT hS,
    show pullMomentum e K = (fun y => legendrePi (triadMetric e y) (X y)) by rfl,
    imported_kinetic _ X x hq, eqv]
  dsimp only [X]; ring

#print axioms legendre_trace
#print axioms imported_kinetic
#print axioms holst_to_imported_kinetic
end
end LQG.Canonical
