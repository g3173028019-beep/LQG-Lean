import LQG.Kinematics.FluxCartan
import LQG.Kinematics.SpinAxis
/-! All internal unit directions and both endpoint signs, with the actual
2x2 insertion matrix obtained by differentiating exponentials in SU(2).
Source and target agree with h ↦ g_s h g_t⁻¹ in the graph conventions. -/
noncomputable section
namespace LQG.Kinematics.Graph.VectorFlux
open SpinAxis MeasureTheory Matrix
inductive Endpoint where | source | target

def kick (η : Endpoint) (n : Direction) (t : ℝ) (U : SU2) : SU2 :=
  match η with
  | .source => curve n t * U
  | .target => U * curve n (-t)

def insertion (η : Endpoint) (n : Direction) (U : SU2) : Matrix (Fin 2) (Fin 2) ℂ :=
  match η with
  | .source => generator n * U.val
  | .target => -(U.val * generator n)

theorem kick_zero (η : Endpoint) (n : Direction) (U : SU2) : kick η n 0 U = U := by
  cases η <;> simp [kick, curve_zero]

theorem kick_tangent (η : Endpoint) (n : Direction) (U : SU2) (i j : Fin 2) :
    HasDerivAt (fun t => (kick η n t U).val i j) (insertion η n U i j) 0 := by
  cases η with
  | source =>
    change HasDerivAt (fun t => ((curve n t).val * U.val) i j) ((generator n * U.val) i j) 0
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ => (curve_tangent n i k).mul_const (U.val k j)
  | target =>
    have pos : HasDerivAt (fun t => (U.val * (curve n t).val) i j) ((U.val * generator n) i j) 0 := by
      simp only [Matrix.mul_apply]
      exact HasDerivAt.fun_sum fun k _ => (curve_tangent n k j).const_mul (U.val i k)
    have neg := pos.scomp_of_eq 0 (hasDerivAt_neg (0:ℝ)) (neg_zero.symm)
    simpa only [kick, insertion, Submonoid.coe_mul, Matrix.neg_apply, Function.comp_def, neg_one_smul]
      using neg

variable {E : Type*} [DecidableEq E]

def evolve (η : Endpoint) (n : Direction) (e : E) (t : ℝ) (a : E → SU2) (f : E) : SU2 :=
  if f = e then kick η n t (a f) else a f

theorem evolve_zero (η : Endpoint) (n : Direction) (e : E) (a : E → SU2) :
    evolve η n e 0 a = a := by funext f; simp [evolve,kick_zero]

def Dom (η : Endpoint) (n : Direction) (e : E) (ψ : (E → SU2) → ℂ) : Prop :=
  ∀ a, DifferentiableAt ℝ (fun t => ψ (evolve η n e t a)) 0

def X (η : Endpoint) (n : Direction) (e : E) (ψ : (E → SU2) → ℂ) (a : E → SU2) : ℂ :=
  deriv (fun t => ψ (evolve η n e t a)) 0

theorem edge_tangent (η : Endpoint) (n : Direction) (e f : E) (i j : Fin 2) (a : E → SU2) :
    HasDerivAt (fun t => Flux.hol f i j (evolve η n e t a))
      (if f = e then insertion η n (a f) i j else 0) 0 := by
  by_cases h : f = e
  · simpa only [Flux.hol, evolve, ite_eq_left h] using kick_tangent η n (a f) i j
  · simpa only [Flux.hol, evolve, ite_eq_right h] using hasDerivAt_const (0:ℝ) ((a f).val i j)

theorem multiplication_preserves_domain (η : Endpoint) (n : Direction) (e f : E) (i j : Fin 2)
    {ψ : (E → SU2) → ℂ} (hψ : Dom η n e ψ) :
    Dom η n e (fun a => Flux.hol f i j a * ψ a) :=
  fun a => (edge_tangent η n e f i j a).differentiableAt.mul (hψ a)

theorem matrix_commutator (η : Endpoint) (n : Direction) (e f : E) (i j : Fin 2)
    {ψ : (E → SU2) → ℂ} (hψ : Dom η n e ψ) (a : E → SU2) :
    X η n e (fun b => Flux.hol f i j b * ψ b) a - Flux.hol f i j a * X η n e ψ a =
      (if f = e then insertion η n (a f) i j else 0) * ψ a := by
  have hd := ((edge_tangent η n e f i j a).mul (hψ a).hasDerivAt).deriv
  simp only [evolve_zero] at hd
  exact sub_eq_iff_eq_add.mpr hd

theorem evolve_haar [Fintype E] (η : Endpoint) (n : Direction) (e : E) (t : ℝ) :
    MeasurePreserving (evolve η n e t) (graphHaar E) (graphHaar E) := by
  refine measurePreserving_pi (fun _ : E => H) (fun _ : E => H)
    (f := fun f (u : SU2) => if f = e then kick η n t u else u) ?_
  intro f
  by_cases h : f = e
  · simp only [ite_eq_left h]; cases η with
    | source => exact measurePreserving_mul_left H (curve n t)
    | target => exact measurePreserving_mul_right H (curve n (-t))
  · simp only [ite_eq_right h]; exact MeasurePreserving.id H

#print axioms kick_tangent
#print axioms matrix_commutator
#print axioms evolve_haar
end LQG.Kinematics.Graph.VectorFlux
