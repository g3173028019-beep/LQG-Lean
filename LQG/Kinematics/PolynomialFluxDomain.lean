import LQG.Kinematics.VectorFlux
import LQG.Kinematics.MatrixCoefficientDensity
import Mathlib.Analysis.Calculus.Deriv.Star

/-! A concrete common dense invariant domain: for *every* finite graph matrix
*-polynomial its derivative along any physical endpoint flux is still a matrix
*-polynomial. This is a statement about specified functions and derivatives;
it does not infer essential self-adjointness from invariance alone. -/
noncomputable section
namespace LQG.Kinematics.Graph.VectorFlux
open MeasureTheory SpinAxis
variable {E : Type*} [Fintype E] [DecidableEq E]
private abbrev Poly (E : Type*) [Fintype E] := cylindricalPolynomial E
private def atom (e : E) (i j : Fin 2) : Poly E := ⟨_,entry_mem E e i j⟩
private def atomD (η : Endpoint) (n : Direction) (e f : E) (i j : Fin 2) : Poly E :=
  if f = e then match η with
    | .source => ∑ k, algebraMap ℂ (Poly E) (generator n i k) * atom f k j
    | .target => -(∑ k, atom f i k * algebraMap ℂ (Poly E) (generator n k j))
  else 0

private theorem atomD_eval (η : Endpoint) (n : Direction) (e f : E) (i j : Fin 2) (a : E → SU2) :
    ((atomD η n e f i j : Poly E) : C(E → SU2,ℂ)) a =
      if f = e then insertion η n (a f) i j else 0 := by
  by_cases h : f = e
  · cases η <;>
      simp [atomD, h, atom, insertion, Matrix.mul_apply, Fin.sum_univ_two, edgeEntry]
  · simp [atomD,h]

/-- The output is an explicit member of the same star-polynomial algebra, not
merely a differentiable function or an almost-everywhere existence assertion. -/
theorem polynomial_derivative (η : Endpoint) (n : Direction) (e : E)
    (p : C(E → SU2,ℂ)) (hp : p ∈ cylindricalPolynomial E) :
    ∃ q : cylindricalPolynomial E, ∀ a, HasDerivAt (fun t => p (evolve η n e t a))
      ((q : C(E → SU2,ℂ)) a) 0 := by
  refine StarAlgebra.adjoin_induction (p := fun p _ => ∃ q : cylindricalPolynomial E,
    ∀ a, HasDerivAt (fun t => p (evolve η n e t a)) ((q : C(E → SU2,ℂ)) a) 0) ?_ ?_ ?_ ?_ ?_ hp
  · rintro p ⟨f,i,j,rfl⟩
    refine ⟨atomD η n e f i j, ?_⟩
    intro a
    rw [atomD_eval]
    exact edge_tangent η n e f i j a
  · intro c; exact ⟨0, fun _ => hasDerivAt_const (0:ℝ) c⟩
  · rintro p r _ _ ⟨dp, hdp⟩ ⟨dr, hdr⟩
    exact ⟨dp+dr,fun a => (hdp a).fun_add (hdr a)⟩
  · rintro p r hp hr ⟨dp,hdp⟩ ⟨dr,hdr⟩
    refine ⟨dp * ⟨r,hr⟩ + ⟨p,hp⟩ * dr, ?_⟩
    intro a
    change HasDerivAt (fun t => p (evolve η n e t a) * r (evolve η n e t a))
      ((dp : C(E → SU2,ℂ)) a * r a + p a * (dr : C(E → SU2,ℂ)) a) 0
    have h := (hdp a).fun_mul (hdr a)
    simpa only [evolve_zero] using h
  · rintro p _ ⟨dp,hdp⟩
    exact ⟨star dp, fun a => (hdp a).star⟩

theorem polynomial_preserved_by_flux (η : Endpoint) (n : Direction) (e : E)
    (p : cylindricalPolynomial E) :
    ∃ q : cylindricalPolynomial E, ∀ a, X η n e (p : C(E → SU2,ℂ)) a = (q : C(E → SU2,ℂ)) a := by
  obtain ⟨q,hq⟩ := polynomial_derivative η n e p p.property
  exact ⟨q, fun a => (hq a).deriv⟩

#print axioms polynomial_derivative
#print axioms polynomial_preserved_by_flux
end LQG.Kinematics.Graph.VectorFlux
