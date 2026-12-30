import LQG.Kinematics.PeterWeylGraph
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The explicit Peter–Weyl Hilbert basis and Parseval identity for any
finite graph. Each edge carries twice the physical spin and both magnetic
indices, with basis normalization ∏_e sqrt(2j_e+1). -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin.PW
open MeasureTheory
open scoped InnerProductSpace
variable (E : Type*) [Fintype E]
attribute [local instance] Classical.decEq

def dimensionProduct (s : E → Label) : ℝ := ∏ e, ((s e).twiceJ + 1 : ℝ)
theorem dimension_pos (s : E → Label) : 0 < dimensionProduct E s := by
  apply Finset.prod_pos; intro e _; positivity
def scale (s : E → Label) : ℂ := ↑(Real.sqrt (dimensionProduct E s))
theorem scale_ne (s : E → Label) : scale E s ≠ 0 := by
  unfold scale
  exact_mod_cast (Real.sqrt_pos.2 (dimension_pos E s)).ne'
def state (s : E → Label) : Space E := scale E s • embed (graphCoefficient E s)

theorem unscaled_inner (s t : E → Label) :
    inner ℂ (embed (graphCoefficient E s)) (embed (graphCoefficient E t)) =
      if t=s then ∏ e, ((t e).twiceJ + 1 : ℂ)⁻¹ else 0 := by
  rw [L2.inner_def]
  calc
    _ = ∫ a, tensorCoefficient t a * star (tensorCoefficient s a) ∂graphHaar E := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (graphHaar E) (graphCoefficient E s),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (graphHaar E) (graphCoefficient E t)] with a ha hb
      change inner ℂ (embed (graphCoefficient E s) a) (embed (graphCoefficient E t) a) = _
      rw [ha,hb,RCLike.inner_apply]; rfl
    _ = _ := graph_schur t s

theorem state_orthonormal : Orthonormal ℂ (state E) := by
  rw [orthonormal_iff_ite]
  intro s t
  change inner ℂ (scale E s • _) (scale E t • _) = _
  rw [inner_smul_left,inner_smul_right,unscaled_inner]
  by_cases h : s=t
  · subst t
    simp only [ite_true,eq_self_iff_true,scale,Complex.conj_ofReal]
    rw [Finset.prod_inv_distrib]
    have e : ∏ a, ((s a).twiceJ + 1 : ℂ) = (dimensionProduct E s : ℂ) := by
      simp [dimensionProduct]
    rw [e]
    have hsq : (Real.sqrt (dimensionProduct E s) : ℂ)^2 = ↑(dimensionProduct E s) := by
      exact_mod_cast Real.sq_sqrt (dimension_pos E s).le
    have hne : (dimensionProduct E s : ℂ) ≠ 0 := by exact_mod_cast (dimension_pos E s).ne'
    field_simp
    linear_combination hsq
  · simp [h,Ne.symm h]

theorem state_total : ⊤ ≤ (Submodule.span ℂ (Set.range (state E))).topologicalClosure := by
  let K := Submodule.span ℂ (Set.range (state E))
  have hl : graphSpan E ≤ K.comap (embed (E := E)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro f ⟨s,rfl⟩
    change embed (graphCoefficient E s) ∈ K
    have hm : state E s ∈ K := Submodule.subset_span ⟨s,rfl⟩
    have hc := K.smul_mem (scale E s)⁻¹ hm
    simpa [state,smul_smul,scale_ne E s] using hc
  have hs : Set.range (fun q : graphSpan E => embed (q : C(E → SU2,ℂ))) ⊆ (K : Set (Space E)) := by
    rintro q ⟨p,rfl⟩; exact hl p.property
  intro x _
  exact closure_mono hs (graph_L2_total E x)

def basis : HilbertBasis (E → Label) ℂ (Space E) := HilbertBasis.mk (state_orthonormal E) (state_total E)
@[simp] theorem basis_apply (s : E → Label) : basis E s = state E s := by
  rw [basis,HilbertBasis.coe_mk]

theorem parseval (ψ : Space E) : ∑' s : E → Label, ‖inner ℂ (state E s) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simpa using (basis E).tsum_norm_inner_sq ψ

#print axioms state_orthonormal
#print axioms state_total
#print axioms parseval
end LQG.Kinematics.Graph.Spin.PW
