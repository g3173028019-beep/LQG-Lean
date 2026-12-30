import LQG.Kinematics.GaussProjector
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The finite graph Gauss law as an orthogonal projection on the full complex
L² Hilbert space. Fixed by every vertex gauge transformation means equality
of L² classes for each transformation, not pointwise equality of representatives. -/
noncomputable section
namespace LQG.Kinematics.Graph
open MeasureTheory
open scoped InnerProductSpace
variable {V E : Type*} [Fintype V] [Fintype E] (Γ : Graph V E)
abbrev Space (E : Type*) [Fintype E] := Lp ℂ 2 (graphHaar E)
abbrev embed : C(E → SU2,ℂ) →L[ℂ] Space E := ContinuousMap.toLp 2 (graphHaar E) ℂ

def gaugeL2 (g : V → SU2) : Space E →ₗᵢ[ℂ] Space E :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (graph_gauge_haar Γ g)

def orbit (f : C(E → SU2,ℂ)) : C(V → SU2,C(E → SU2,ℂ)) := by
  let A : (V → SU2) × (E → SU2) → E → SU2 := fun z => Γ.gauge z.1 z.2
  have hc : Continuous A := by
    apply continuous_pi
    intro e
    change Continuous (fun z : (V → SU2) × (E → SU2) =>
      z.1 (Γ.source e) * z.2 e * (z.1 (Γ.target e))⁻¹)
    fun_prop
  let F : C((V → SU2) × (E → SU2),ℂ) := ⟨fun z => f (A z), f.continuous.comp hc⟩
  exact F.curry

theorem gaugeL2_embed (f : C(E → SU2,ℂ)) (g : V → SU2) :
    Γ.gaugeL2 g (embed f) = embed (Γ.orbit f g) := by
  apply Lp.ext
  have h := Lp.coeFn_compMeasurePreserving (embed f) (graph_gauge_haar Γ g)
  have A := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (graphHaar E) f
  have B := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (graphHaar E) (Γ.orbit f g)
  exact h.trans (((graph_gauge_haar Γ g).quasiMeasurePreserving.ae_eq_comp A).trans B.symm)

theorem gauss_bochner (f : C(E → SU2,ℂ)) :
    Γ.gaussMean f = ∫ g, Γ.orbit f g ∂graphHaar V := by
  ext a
  rw [ContinuousMap.integral_apply ((Γ.orbit f).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  rfl

/-- The actual fixed subspace of all finite graph square-integrable states. -/
def gaussSpace : Submodule ℂ (Space E) where
  carrier := {f | ∀ g : V → SU2, Γ.gaugeL2 g f = f}
  zero_mem' _ := map_zero _
  add_mem' hf hh g := by rw [map_add,hf g,hh g]
  smul_mem' z f hf g := by rw [map_smul,hf g]

theorem gaussSpace_closed : IsClosed (Γ.gaussSpace : Set (Space E)) := by
  change IsClosed {f | ∀ g : V → SU2, Γ.gaugeL2 g f = f}
  have ht : {f : Space E | ∀ g : V → SU2, Γ.gaugeL2 g f = f} =
      ⋂ g : V → SU2, {f : Space E | Γ.gaugeL2 g f = f} := by ext; simp
  rw [ht]; exact isClosed_iInter fun g => isClosed_eq (Γ.gaugeL2 g).continuous continuous_id

instance gaussComplete : CompleteSpace Γ.gaussSpace := Γ.gaussSpace_closed.completeSpace_coe

theorem embed_gauss_mem (f : C(E → SU2,ℂ)) : embed (Γ.gaussMean f) ∈ Γ.gaussSpace := by
  intro g
  rw [gaugeL2_embed]
  apply congrArg (embed (E := E))
  apply ContinuousMap.ext; intro a
  exact Γ.gaussMean_invariant f a g

theorem gauss_projector_toLp (f : C(E → SU2,ℂ)) :
    Γ.gaussSpace.starProjection (embed f) = embed (Γ.gaussMean f) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (Γ.embed_gauss_mem f) ?_
  rw [Submodule.mem_orthogonal]
  intro h hh
  rw [inner_sub_right,sub_eq_zero]
  have H (g : V → SU2) : inner ℂ h (embed (Γ.orbit f g)) = inner ℂ h (embed f) := by
    rw [← gaugeL2_embed]
    have hi := (Γ.gaugeL2 g).inner_map_map h (embed f)
    rw [hh g] at hi; exact hi
  rw [gauss_bochner]
  let T := (innerSL ℂ h).comp (embed (E := E))
  have ht := T.integral_comp_comm (μ := graphHaar V) ((Γ.orbit f).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
  change inner ℂ h (embed f) = T (∫ g, Γ.orbit f g ∂graphHaar V)
  rw [← ht]
  change inner ℂ h (embed f) = ∫ g, inner ℂ h (embed (Γ.orbit f g)) ∂graphHaar V
  simp_rw [H]; simp

#print axioms gaussSpace_closed
#print axioms gauss_projector_toLp
end LQG.Kinematics.Graph
