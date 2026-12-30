import LQG.Canonical.CoframeVariation

/-! # Canonical one-form equivalence across the Holst–ADM Legendre map
Pointwise, for either coframe orientation, πδq = −2 s K·δE. This is proved
for arbitrary variation from actual δE and δq, not assumed as the definition
of π. The canonical potentials 2sEδK and πδq consequently differ by the
exact variation of 2sE·K. `SymplecticBoundary` computed the *other*, spatial
boundary term from δΓ; these are different mechanisms.
-/
namespace LQG.Canonical
open Matrix
noncomputable section

private theorem cofactor_K_pair (p K : FiberForm) (hn : fiberDet p ≠ 0) (a b : Coord) :
    K a ⬝ᵥ fiberFlux p b = fiberDet p*(mixedExtrinsic p K b a) := by
  simp only [mixedExtrinsic, Matrix.of_apply, dualFrame, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm (K a)]; field_simp

theorem cof_kinetic_pair (p K : FiberForm) (hn : fiberDet p ≠ 0) (B : M3) :
    fiberPair K (cofVar p (deform B p)) =
      fiberDet p * (B.trace*(mixedExtrinsic p K).trace-(B.transpose*mixedExtrinsic p K).trace) := by
  simp only [fiberPair, cof_deform, dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul,
    cofactor_K_pair p K hn, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three]
  ring

private theorem tr_metric_variation (q P B : M3) (hq : q.transpose=q) (hp : P.transpose=P) :
    (P*(B*q+q*B.transpose)).trace=2*((P*q)*B.transpose).trace := by
  have h : (P*(B*q)).trace=((P*q)*B.transpose).trace := calc
    _ = ((P*(B*q)).transpose).trace := (Matrix.trace_transpose _).symm
    _ = ((q*B.transpose)*P).trace := by simp only [Matrix.transpose_mul,hq,hp]
    _ = (P*(q*B.transpose)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by rw [Matrix.mul_assoc]
  rw [Matrix.mul_add,Matrix.trace_add,h,← Matrix.mul_assoc]; ring

def orientation (p : FiberForm) : ℝ := |fiberDet p|/fiberDet p

/-- The ADM one-form is evaluated on the *same* general coframe variation as the
one-form dual to densitized triad on the Gauss surface. Units are 16πG=1. -/
theorem momentum_variation_pair (p K : FiberForm) (hn : fiberDet p ≠ 0)
    (hs : ∀ a b, K a ⬝ᵥ p b=K b ⬝ᵥ p a) (v : FiberForm) :
    let B := tangentMatrix p v
    let q := metricMat p
    let P := legendrePi q (mixedExtrinsic p K)
    (P * (B*q+q*B.transpose)).trace =
       -2*orientation p * fiberPair K (cofVar p v) := by
  let B := tangentMatrix p v
  let q := metricMat p
  let X := mixedExtrinsic p K
  let P := legendrePi q X
  change (P*(B*q+q*B.transpose)).trace= -2*orientation p*fiberPair K (cofVar p v)
  have hq : q.transpose=q := by dsimp [q,metricMat]; simp
  have hp : P.transpose=P := legendre_momentum_symmetric p K hn hs
  have hu : IsUnit q.det := by dsimp [q]; rw [det_metricMat]; exact (pow_ne_zero _ hn).isUnit
  have hv : Real.sqrt q.det=|fiberDet p| := by dsimp [q]; rw [det_metricMat,Real.sqrt_sq_eq_abs]
  rw [tr_metric_variation q P B hq hp,show P*q=_ from legendre_lower q X hu,Matrix.smul_mul,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,Matrix.trace_smul,Matrix.trace_sub,
    Matrix.trace_smul,Matrix.trace_transpose, hv,Matrix.trace_mul_comm X B.transpose]
  rw [← deform_spans p v hn,cof_kinetic_pair p K hn]
  simp only [B, X, orientation, smul_eq_mul]
  field_simp [hn]
  ring

/-- Genuine time derivative of the generator E·K along simultaneous independent
variations of e and K. -/
theorem generator_derivative (p v K U : FiberForm) :
    HasDerivAt (fun t => fiberPair (fiberFlux (perturbRows p v t)) (perturbRows K U t))
      (fiberPair K (cofVar p v) + fiberPair (fiberFlux p) U) 0 := by
  have dk (a i : Coord) : HasDerivAt (fun t => perturbRows K U t a i) (U a i) 0 := by
    simpa [perturbRows] using (hasDerivAt_const (0:ℝ) (K a i)).fun_add
      ((hasDerivAt_id' (0:ℝ)).mul_const (U a i))
  have pair (a i : Coord) : HasDerivAt (fun t =>
      fiberFlux (perturbRows p v t) a i * perturbRows K U t a i)
      (K a i * cofVar p v a i + fiberFlux p a i * U a i) 0 := by
    simpa only [perturbRows_zero,mul_comm (cofVar p v a i)] using
      (cof_derivative p v a i).fun_mul (dk a i)
  have both := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => pair a i
  simpa only [fiberPair,dotProduct,Finset.sum_add_distrib] using both

theorem potential_exact_difference (p v K U : FiberForm) (hn : fiberDet p ≠ 0)
    (hs : ∀ a b, K a ⬝ᵥ p b=K b ⬝ᵥ p a) :
    let B := tangentMatrix p v
    let q := metricMat p
    let P := legendrePi q (mixedExtrinsic p K)
    2*orientation p * fiberPair (fiberFlux p) U - (P*(B*q+q*B.transpose)).trace =
      deriv (fun t => 2*orientation p *
         fiberPair (fiberFlux (perturbRows p v t)) (perturbRows K U t)) 0 := by
  dsimp only
  rw [momentum_variation_pair p K hn hs v,
    ((generator_derivative p v K U).const_mul (2*orientation p)).deriv]
  ring

#print axioms momentum_variation_pair
#print axioms potential_exact_difference
end
end LQG.Canonical
