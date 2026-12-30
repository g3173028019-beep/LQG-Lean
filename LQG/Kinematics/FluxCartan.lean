import LQG.Kinematics.HaarRefinement
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Left endpoint electric flux on a fixed edge. We use the Cartan
one-parameter subgroup diag(exp(it/2),exp(-it/2)); the dimensionless
operator is -i d/dt. No self-adjoint-domain or surface-intersection
classification is inferred from the common differentiation domain. -/
noncomputable section
namespace LQG.Kinematics.Graph.Flux
open Complex Matrix MeasureTheory

def torus (z : Circle) : SU2 := ⟨Matrix.diagonal ![(z : ℂ),((z⁻¹ : Circle) : ℂ)], by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
        Complex.mul_conj, -Circle.coe_inv]
  · simp⟩

def turn (t : ℝ) : SU2 := torus (Circle.exp (t/2))

def weight (i : Fin 2) : ℝ := ![1/2, -1/2] i

def oscillator (w t : ℝ) : ℂ := Complex.exp ((w : ℂ) * t * I)

private theorem osc_zero (w : ℝ) : oscillator w 0 = 1 := by simp [oscillator]

theorem oscillator_tangent (w : ℝ) :
    HasDerivAt (oscillator w) ((w:ℂ)*I) 0 := by
  have d : HasDerivAt (fun z : ℂ => Complex.exp ((w:ℂ) * z * I)) ((w:ℂ)*I) (↑(0:ℝ) : ℂ) := by
    simpa using (((hasDerivAt_id (0:ℂ)).const_mul (w:ℂ)).mul_const I).cexp
  exact d.comp_ofReal

theorem turn_row (t : ℝ) (U : SU2) (i j : Fin 2) :
    (turn t * U).val i j = oscillator (weight i) t * U.val i j := by
  change ((turn t).val * U.val) i j = _
  simp only [turn, torus, Matrix.diagonal_mul]
  fin_cases i
  · simp [weight, oscillator, Circle.coe_exp, div_eq_mul_inv, mul_comm]
  · simp [weight, oscillator, Circle.coe_exp, div_eq_mul_inv,
        ← Complex.exp_neg, mul_comm]

theorem turn_zero : turn 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn, torus]

variable {E : Type*} [DecidableEq E]
/-- Translation at *one* edge; no action on spectator edges. -/
def shift (e : E) (t : ℝ) (a : E → SU2) (f : E) : SU2 :=
  if f = e then turn t * a f else a f

theorem shift_zero (e : E) (a : E → SU2) : shift e 0 a = a := by
  funext f; simp [shift, turn_zero]

def hol (f : E) (i j : Fin 2) (a : E → SU2) : ℂ := (a f).val i j

def multiplier (e f : E) (i : Fin 2) : ℂ :=
  if f = e then (weight i : ℂ) * I else 0

theorem hol_tangent (e f : E) (i j : Fin 2) (a : E → SU2) :
    HasDerivAt (fun t : ℝ => hol f i j (shift e t a)) (multiplier e f i * hol f i j a) 0 := by
  by_cases h : f = e
  · subst f
    simpa [hol, shift, multiplier, turn_row] using (oscillator_tangent (weight i)).mul_const ((a e).val i j)
  · simpa [hol, shift, h, multiplier] using (hasDerivAt_const (0:ℝ) ((a f).val i j))

def Domain (e : E) (ψ : (E → SU2) → ℂ) : Prop :=
  ∀ a, DifferentiableAt ℝ (fun t : ℝ => ψ (shift e t a)) 0

def X (e : E) (ψ : (E → SU2) → ℂ) (a : E → SU2) : ℂ :=
  deriv (fun t : ℝ => ψ (shift e t a)) 0

theorem hol_domain (e f : E) (i j : Fin 2) : Domain e (hol f i j) :=
  fun a => (hol_tangent e f i j a).differentiableAt

theorem hol_mul_domain (e f : E) (i j : Fin 2) {ψ : (E → SU2) → ℂ} (hψ : Domain e ψ) :
    Domain e (fun a => hol f i j a * ψ a) :=
  fun a => (hol_tangent e f i j a).differentiableAt.mul (hψ a)

/-- Leibniz on the common derivative domain, with the actual weight insertion
at this edge and zero when the holonomy and flux are on distinct edges. -/
theorem holonomy_flux_commutator (e f : E) (i j : Fin 2) {ψ : (E → SU2) → ℂ}
    (hψ : Domain e ψ) (a : E → SU2) :
    X e (fun b => hol f i j b * ψ b) a - hol f i j a * X e ψ a =
      multiplier e f i * hol f i j a * ψ a := by
  have h := ((hol_tangent e f i j a).mul (hψ a).hasDerivAt).deriv
  simp only [shift_zero] at h
  exact sub_eq_iff_eq_add.mpr h

theorem shift_preserves_graphHaar [Fintype E] (e : E) (t : ℝ) :
    MeasurePreserving (shift e t) (graphHaar E) (graphHaar E) := by
  refine measurePreserving_pi (fun _ : E => H) (fun _ : E => H)
    (f := fun f (u : SU2) => if f = e then turn t * u else u) ?_
  intro f
  by_cases h : f = e
  · simp only [ite_eq_left h]
    exact measurePreserving_mul_left H (turn t)
  · simp only [ite_eq_right h]
    exact MeasurePreserving.id H

#print axioms hol_tangent
#print axioms holonomy_flux_commutator
#print axioms shift_preserves_graphHaar
end LQG.Kinematics.Graph.Flux
