import LQG.Canonical.HLLNativeFiniteWords
import Mathlib.Algebra.Star.Module
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.NoncommRing

/-! Exact original HLL gauge-index contraction algebra, for the actual
finite spin-core operator star algebra. This is the computational
identity behind the Gauss invariance of Eq. (31), not an assumed
invariant vector-square. -/
namespace LQG.Canonical.HLLGaugeMatrixAlgebra
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
abbrev M2 := Matrix (Fin 2) (Fin 2) A
abbrev C2 := Matrix (Fin 2) (Fin 2) ℂ

/-- Scalar SU(2) gauge matrices act by central operator coefficients. -/
def lift (g : C2) : M2 A := (algebraMap ℂ A).mapMatrix g
@[simp] theorem lift_apply (g : C2) (i j : Fin 2) : lift A g i j = algebraMap ℂ A (g i j) := rfl
@[simp] theorem lift_mul (g h : C2) : lift A (g*h) = lift A g * lift A h := map_mul _ _ _
@[simp] theorem lift_one : lift A (1:C2) = 1 := map_one _
@[simp] theorem lift_star (g : C2) : lift A (star g) = star (lift A g) := by
  ext i j
  exact algebraMap_star_comm (g j i)

/-- Only scalar matrices may be cycled through an operator trace. -/
theorem trace_scalar_cycle (g : C2) (X : M2 A) :
    trace (lift A g * X) = trace (X * lift A g) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact Algebra.commutes (g i j) (X j i)

def gaugeM (g : C2) (X : M2 A) : M2 A := lift A g * X * star (lift A g)

theorem lifted_unitary (g : C2) (hg : star g*g=1) : star (lift A g)*lift A g=1 := by
  rw [← lift_star,← lift_mul,hg,lift_one]

theorem trace_gauge (g : C2) (hg : star g*g=1) (X : M2 A) :
    trace (gaugeM A g X) = trace X := by
  rw [gaugeM, ← lift_star, ← trace_scalar_cycle, ← mul_assoc,
    ← lift_mul, hg, lift_one, one_mul]

theorem gauge_mul (g : C2) (hg : star g*g=1) (X Y : M2 A) :
    gaugeM A g (X*Y) = gaugeM A g X * gaugeM A g Y := by
  unfold gaugeM
  simp only [mul_assoc]
  rw [← mul_assoc (star (lift A g)) (lift A g) (Y * star (lift A g)),
    lifted_unitary A g hg,one_mul]

theorem gauge_star (g : C2) (X : M2 A) :
    gaugeM A g (star X) = star (gaugeM A g X) := by
  simp [gaugeM, mul_assoc]

def diagOp (q : A) : M2 A := diagonal (fun _ => q)

theorem scalar_diag_comm (g : C2) (q : A) : lift A g * diagOp A q = diagOp A q * lift A g := by
  ext i j
  rw [diagOp, Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact Algebra.commutes (g i j) q

/-- Actual HLL coframe h[h^-1,V], with an arbitrary genuine operator
V on the right spin-core algebra. The oriented source/target gauge
matrices occur at precisely the correct endpoints. -/
def coframeM (h hi : M2 A) (q : A) : M2 A := h*(hi*diagOp A q-diagOp A q*hi)

theorem coframe_covariance (g t : C2) (ht : star t*t=1) (h hi : M2 A) (q : A) :
    coframeM A (lift A g*h*star (lift A t)) (lift A t*hi*star (lift A g)) q =
      gaugeM A g (coframeM A h hi q) := by
  have h₁ : lift A t*hi*star (lift A g)*diagOp A q =
      lift A t*(hi*diagOp A q)*star (lift A g) := by
    rw [← lift_star]
    simp only [mul_assoc]
    rw [scalar_diag_comm A]
  have h₂ : diagOp A q*(lift A t*hi*star (lift A g)) =
      lift A t*(diagOp A q*hi)*star (lift A g) := by
    simp only [mul_assoc]
    rw [← mul_assoc, ← scalar_diag_comm A, mul_assoc]
  unfold coframeM gaugeM
  rw [h₁,h₂,← sub_mul,← mul_sub]
  simp only [mul_assoc]
  rw [← mul_assoc (star (lift A t)) (lift A t),lifted_unitary A t ht,one_mul]

/-- Matrix trace of the original Pauli insertion tau^a. -/
def vectorTrace (a : Fin 3) (X : M2 A) : A :=
  trace (lift A (fun i j => LQG.Canonical.HLLNativeFiniteWords.tau a i j) * X)

/-- The **actual** original three Pauli traces, including their
imaginary factors and the second generator's real antisymmetric signs. -/
theorem vectorTrace_zero (X : M2 A) : vectorTrace A 0 X = (-Complex.I) • (X 1 0 + X 0 1) := by
  simp only [vectorTrace,trace,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_two]
  change ((algebraMap ℂ A) 0 * X 0 0 + (algebraMap ℂ A) (-Complex.I) * X 1 0) +
    ((algebraMap ℂ A) (-Complex.I) * X 0 1 + (algebraMap ℂ A) 0 * X 1 1) = _
  simp [Algebra.smul_def,mul_add]

theorem vectorTrace_one (X : M2 A) : vectorTrace A 1 X = X 0 1-X 1 0 := by
  simp only [vectorTrace,trace,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_two]
  change ((algebraMap ℂ A) 0 * X 0 0 + (algebraMap ℂ A) (-1) * X 1 0) +
    ((algebraMap ℂ A) 1 * X 0 1 + (algebraMap ℂ A) 0 * X 1 1) = _
  simp [sub_eq_add_neg,add_comm]

theorem vectorTrace_two (X : M2 A) : vectorTrace A 2 X = (-Complex.I) • (X 0 0-X 1 1) := by
  simp only [vectorTrace,trace,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_two]
  change ((algebraMap ℂ A) (-Complex.I) * X 0 0 + (algebraMap ℂ A) 0 * X 1 0) +
    ((algebraMap ℂ A) 0 * X 0 1 + (algebraMap ℂ A) Complex.I * X 1 1) = _
  simp [Algebra.smul_def,mul_sub,sub_eq_add_neg,mul_add]

def gram (q : A) : A := star q*q

theorem gram_smul_minusI (q : A) : gram A ((-Complex.I) • q) = gram A q := by
  simp [gram,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I]

/-- The original vector square is the Hilbert/adjoint Gram of all
three trace components. Exact Pauli trace completeness identity in
this NONCOMMUTATIVE operator algebra. -/
theorem vector_gram_identity (X : M2 A) :
    (∑ a : Fin 3, gram A (vectorTrace A a X)) =
      2 * trace (star X*X) - gram A (trace X) := by
  rw [Fin.sum_univ_three,vectorTrace_zero,vectorTrace_one,vectorTrace_two,
    gram_smul_minusI,gram_smul_minusI]
  simp only [gram,star_add,star_sub,trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.star_apply,
    Fin.sum_univ_two]
  noncomm_ring

/-- The genuine HLL vector-square gauge invariance, proved by the
Pauli identity rather than presuming the summed constraint commutes. -/
theorem vector_gram_covariance (g : C2) (hg : star g*g=1) (X : M2 A) :
    (∑ a : Fin 3, gram A (vectorTrace A a (gaugeM A g X))) =
      ∑ a : Fin 3, gram A (vectorTrace A a X) := by
  rw [vector_gram_identity,vector_gram_identity,← gauge_star,← gauge_mul A g hg,
    trace_gauge A g hg,trace_gauge A g hg]

#print axioms trace_scalar_cycle
#print axioms trace_gauge
#print axioms coframe_covariance
#print axioms vector_gram_identity
#print axioms vector_gram_covariance
end
end LQG.Canonical.HLLGaugeMatrixAlgebra
