import LQG.Kinematics.GaussHilbert

/-! Density extends to the full fixed Hilbert subspace (not merely continuous
invariants). Square-integrable invariant states are norm limits of actual
Haar-averaged fundamental edge matrix star-polynomials. -/
noncomputable section
namespace LQG.Kinematics.Graph
open MeasureTheory
variable {V E : Type*} [Fintype V] [Fintype E] (Γ : Graph V E)

def polynomialState (p : cylindricalPolynomial E) : Γ.gaussSpace :=
  ⟨embed (Γ.gaussMean p), Γ.embed_gauss_mem p⟩

theorem gauge_polynomial_L2_total : DenseRange Γ.polynomialState := by
  let P := Γ.gaussSpace.orthogonalProjectionOnto
  have hp : Function.Surjective P := fun p => ⟨p, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self p⟩
  have heq : Γ.polynomialState =
      P ∘ (fun p : cylindricalPolynomial E => embed (p : C(E → SU2,ℂ))) := by
    funext p; apply Subtype.ext
    exact (Γ.gauss_projector_toLp p).symm
  rw [heq]
  exact hp.denseRange.comp (graph_polynomial_L2_total E) P.continuous

#print axioms gauge_polynomial_L2_total
end LQG.Kinematics.Graph
