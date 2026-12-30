import LQG.Geometry.PhysicalGraspCasimir
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! All-spin angular generator linear norm bound from the actual
group-derived magnetic Casimir, as used by the original HLL
vector-operator-closure proof. This is the operator norm on the
normalized finite magnetic Hilbert block, not entrywise sup norm. -/
namespace LQG.Canonical.HLLActualFluxNorm
open Matrix
open scoped Matrix InnerProductSpace
open LQG.Geometry.ActualAL LQG.Geometry.PhysicalGraspCasimir
open LQG.Geometry.PauliGrasp
noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E]
abbrev magnetic (n : E→ℕ) := EuclideanSpace ℂ (SpinBasis n)

def flux (n : E→ℕ) (e : E) (a : Axis) : magnetic n→L[ℂ] magnetic n :=
  Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=SpinBasis n) (geomLegs n e a)

theorem flux_selfAdj (n : E→ℕ) (e : E) (a : Axis) :
    IsSelfAdjoint (flux n e a) := by
  change star (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=SpinBasis n) (geomLegs n e a)) = _
  rw [←map_star]
  exact congrArg (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=SpinBasis n)) (legs_herm n e a)

theorem flux_casimir (n : E→ℕ) (e : E) :
    flux n e .x * flux n e .x + flux n e .y * flux n e .y +
      flux n e .z * flux n e .z =
      spinCoeff (n e) • (1 : magnetic n→L[ℂ] magnetic n) := by
  have he := congrArg (fun A : Matrix (SpinBasis n) (SpinBasis n) ℂ =>
    Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=SpinBasis n) A) (geom_leg_casimir n e)
  simpa only [flux,LQG.Geometry.GeneralGraspCasimir.cas,LQG.Geometry.GeneralGraspCasimir.dot,
    map_add,map_mul,map_smul,map_one] using he

theorem flux_square_inner (n : E→ℕ) (e : E) (a : Axis) (x : magnetic n) :
    inner ℂ x (flux n e a (flux n e a x)) = inner ℂ (flux n e a x) (flux n e a x) := by
  have h := ContinuousLinearMap.adjoint_inner_right (flux n e a) x (flux n e a x)
  change inner ℂ x ((star (flux n e a)) (flux n e a x)) = _ at h
  rw [show star (flux n e a)=flux n e a from flux_selfAdj n e a] at h
  exact h

theorem flux_normSquares (n : E→ℕ) (e : E) (x : magnetic n) :
    ‖flux n e .x x‖^2+‖flux n e .y x‖^2+‖flux n e .z x‖^2 =
      ((n e : ℝ)/2)*((n e : ℝ)/2+1)*‖x‖^2 := by
  have hc := congrArg (fun A : magnetic n→L[ℂ] magnetic n => inner ℂ x (A x)) (flux_casimir n e)
  change inner ℂ x (flux n e .x (flux n e .x x) +
      flux n e .y (flux n e .y x) + flux n e .z (flux n e .z x)) =
      inner ℂ x (spinCoeff (n e) • x) at hc
  rw [inner_add_right,inner_add_right,flux_square_inner,flux_square_inner,flux_square_inner,
    inner_smul_right] at hc
  have hcoef : spinCoeff (n e) = ((((n e : ℝ)/2)*((n e : ℝ)/2+1) : ℝ) : ℂ) := by
    unfold spinCoeff
    push_cast
    rfl
  rw [hcoef] at hc
  simp only [inner_self_eq_norm_sq_to_K] at hc
  apply Complex.ofReal_injective
  push_cast at hc ⊢
  exact hc

set_option maxHeartbeats 600000 in
theorem flux_norm_linear (n : E→ℕ) (e : E) (a : Axis) :
    ‖flux n e a‖ ≤ (n e : ℝ)+1 := by
  refine ContinuousLinearMap.opNorm_le_bound (f:=flux n e a) (show (0:ℝ)≤(n e:ℝ)+1 by positivity) ?_
  intro x
  have h := flux_normSquares n e x
  have hterm : ‖flux n e a x‖^2 ≤ ((n e : ℝ)/2)*((n e : ℝ)/2+1)*‖x‖^2 := by
    cases a <;> nlinarith [sq_nonneg ‖flux n e .x x‖,sq_nonneg ‖flux n e .y x‖,
      sq_nonneg ‖flux n e .z x‖]
  have hh : (n e : ℝ)/2*((n e : ℝ)/2+1) ≤ ((n e : ℝ)+1)^2 := by
    nlinarith [show (0:ℝ)≤(n e : ℝ) by positivity, sq_nonneg (n e : ℝ)]
  have hv := hterm.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg ‖x‖))
  have hz : 0≤((n e : ℝ)+1)*‖x‖ := by positivity
  have hq : ‖flux n e a x‖^2 ≤ (((n e:ℝ)+1)*‖x‖)^2 := by
    rw [mul_pow]; exact hv
  exact le_of_sq_le_sq hq hz

#print axioms flux_casimir
#print axioms flux_normSquares
#print axioms flux_norm_linear
end
end LQG.Canonical.HLLActualFluxNorm
