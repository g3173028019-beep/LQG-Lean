import LQG.Kinematics.PolynomialFluxDomain
import LQG.Kinematics.AxisGroup
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! Integration by parts of the actual SU(2) endpoint derivative in the
finite-graph Haar pairing. We justify interchange of the derivative and
the integral using a uniform bound from compactness of configuration space. -/
noncomputable section
namespace LQG.Kinematics.Graph.VectorFlux
open MeasureTheory SpinAxis
open scoped Topology
variable {E : Type*} [DecidableEq E] (η : Endpoint) (n : Direction) (e : E)

theorem evolve_add (s t : ℝ) (a : E → SU2) :
    evolve η n e (s+t) a = evolve η n e s (evolve η n e t a) := by
  funext f; by_cases h : f = e
  · cases η <;> simp [evolve,h,kick,curve_add,neg_add_rev,mul_assoc]
  · simp [evolve,h]

theorem evolve_continuous (t : ℝ) : Continuous (evolve η n e t) := by
  apply continuous_pi
  intro f
  by_cases h : f = e
  · cases η <;> simp only [evolve,h,kick,ite_true] <;> fun_prop
  · simp only [evolve,h,ite_false]; exact continuous_apply f

variable [Fintype E]

omit [Fintype E] in
theorem transport_derivative (p q : C(E → SU2,ℂ))
    (hq : ∀ a, HasDerivAt (fun t => p (evolve η n e t a)) (q a) 0)
    (a : E → SU2) (s : ℝ) :
    HasDerivAt (fun t => p (evolve η n e t a)) (q (evolve η n e s a)) s := by
  have hc : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id' s).sub_const s
  have hd := (hq (evolve η n e s a)).scomp_of_eq s hc (sub_self s).symm
  simpa only [Function.comp_def, ← evolve_add, sub_add_cancel, one_smul] using hd

theorem transport_integral (p : C(E → SU2,ℂ)) (t : ℝ) :
    (∫ a, p (evolve η n e t a) ∂graphHaar E) = ∫ a, p a ∂graphHaar E := by
  have hm := evolve_haar η n e t
  have hi := integral_map (μ := graphHaar E) hm.measurable.aemeasurable
    (f := fun a => p a) p.continuous.aestronglyMeasurable
  rw [hm.map_eq] at hi
  exact hi.symm

/-- A continuously represented flux derivative integrates to zero: the
uniform derivative bound needed for differentiating Haar is derived from q. -/
theorem derivative_integral_zero (p q : C(E → SU2,ℂ))
    (hq : ∀ a, HasDerivAt (fun t => p (evolve η n e t a)) (q a) 0) :
    (∫ a, q a ∂graphHaar E) = 0 := by
  let F : ℝ → (E → SU2) → ℂ := fun t a => p (evolve η n e t a)
  let D : ℝ → (E → SU2) → ℂ := fun t a => q (evolve η n e t a)
  have cf (t) : Continuous (F t) := p.continuous.comp (evolve_continuous η n e t)
  have cd (t) : Continuous (D t) := q.continuous.comp (evolve_continuous η n e t)
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := graphHaar E) (x₀ := 0) (F := F) (F' := D) (bound := fun _ => ‖q‖)
    (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (cf t).aestronglyMeasurable)
    ((cf 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (cd 0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun a t _ => q.norm_coe_le_norm (evolve η n e t a))
    (integrable_const _) (Filter.Eventually.of_forall fun a t _ => transport_derivative η n e p q hq a t)
  have dc := d.2
  have heq : (fun t => ∫ a, F t a ∂graphHaar E) = (fun _ : ℝ => ∫ a, p a ∂graphHaar E) :=
    funext (fun t => transport_integral η n e p t)
  rw [heq] at dc
  simpa only [D,evolve_zero] using dc.unique (hasDerivAt_const (0:ℝ) (∫ a, p a ∂graphHaar E))

/-- The differential X is skew-symmetric on the common dense invariant algebra
of finite-graph matrix star-polynomials, so -iX is symmetric there. -/
theorem haar_green (p r : cylindricalPolynomial E) :
    (∫ a, star (X η n e (p : C(E → SU2,ℂ)) a) * (r : C(E → SU2,ℂ)) a ∂graphHaar E)
      = -(∫ a, star ((p : C(E → SU2,ℂ)) a) * X η n e (r : C(E → SU2,ℂ)) a ∂graphHaar E) := by
  obtain ⟨dp,hp⟩ := polynomial_derivative η n e p p.property
  obtain ⟨dr,hr⟩ := polynomial_derivative η n e r r.property
  let P : C(E → SU2,ℂ) := p
  let R : C(E → SU2,ℂ) := r
  let Dp : C(E → SU2,ℂ) := dp
  let Dr : C(E → SU2,ℂ) := dr
  have dz := derivative_integral_zero η n e (star P * R) (star Dp * R + star P * Dr) (by
    intro a
    change HasDerivAt (fun t => star (P (evolve η n e t a)) * R (evolve η n e t a))
      (star (Dp a) * R a + star (P a) * Dr a) 0
    simpa only [evolve_zero] using (hp a).star.fun_mul (hr a))
  have pa : X η n e P = fun a => Dp a := funext fun a => (hp a).deriv
  have ra : X η n e R = fun a => Dr a := funext fun a => (hr a).deriv
  change (∫ a, star (X η n e P a) * R a ∂graphHaar E) = -(∫ a, star (P a) * X η n e R a ∂graphHaar E)
  rw [pa,ra]
  apply eq_neg_of_add_eq_zero_left
  have A : Integrable (fun a => star (Dp a) * R a) (graphHaar E) :=
    (Dp.continuous.star.mul R.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have B : Integrable (fun a => star (P a) * Dr a) (graphHaar E) :=
    (P.continuous.star.mul Dr.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (integral_add A B).symm.trans dz

#print axioms derivative_integral_zero
#print axioms haar_green
end LQG.Kinematics.Graph.VectorFlux
