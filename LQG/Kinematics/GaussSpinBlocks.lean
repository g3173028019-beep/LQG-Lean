import LQG.Kinematics.SpinFourier
import LQG.Kinematics.VertexMultiplicity
import Mathlib.LinearAlgebra.Matrix.Rank
/-! Actual Gauss-invariant spin sectors inside graph Haar L². The abstract
magnetic invariant multiplicity is shown to equal the dimension of the
span of *normalised, projected wavefunctions*, including the transpose
necessary when functions rather than kets transform in the magnetic basis. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin.Block
open MeasureTheory PW Matrix Finset
open scoped InnerProductSpace Matrix
variable {V E : Type*} [Fintype V] [Fintype E]
attribute [local instance] Classical.decEq

def labels (n : E→ℕ) (p : Indices n) : E→Label := fun e => ⟨n e,(p e).1,(p e).2⟩
omit [Fintype E] in
theorem labels_injective (n : E→ℕ) : Function.Injective (labels n) := by
  intro p q h; funext e
  have h' := congrFun h e
  have H : (p e).1=(q e).1 ∧ (p e).2=(q e).2 := by simpa [labels,Label.mk.injEq] using h'
  exact Prod.ext H.1 H.2

def mode (n : E→ℕ) (p : Indices n) : Space E := state E (labels n p)
theorem every_mode (s : E→Label) : ∃ (n : E→ℕ) (p : Indices n), state E s=mode n p := by
  let n : E→ℕ := fun e => (s e).twiceJ
  let p : Indices n := fun e => ⟨(s e).src,(s e).tgt⟩
  exact ⟨n,p,rfl⟩
theorem orthonormal (n : E→ℕ) : Orthonormal ℂ (mode n) := (state_orthonormal E).comp _ (labels_injective n)
theorem orthogonal {n m : E→ℕ} (h : n≠m) (p : Indices n) (q : Indices m) :
    inner ℂ (mode n p) (mode m q)=0 := by
  have ne : labels n p ≠ labels m q := fun hh => h (congrArg (fun f => fun e => (f e).twiceJ) hh)
  exact (orthonormal_iff_ite.mp (state_orthonormal E) _ _).trans (ite_eq_right ne)

variable (Γ : Graph V E) (n : E→ℕ)
def projected (p : Indices n) : Γ.gaussSpace := Γ.gaussSpace.orthogonalProjectionOnto (mode n p)
def sector : Submodule ℂ Γ.gaussSpace := Submodule.span ℂ (Set.range (projected Γ n))
instance finsector : FiniteDimensional ℂ (sector Γ n) := Module.Finite.span_of_finite ℂ (Set.finite_range _)

theorem vertexAmps (p q : Indices n) : magneticProjector Γ n p q = ∏ v, vertexProjectorEntry Γ n p q v := by
  change (∫ g, ∏ e, edgeWeight Γ n p q g e ∂graphHaar V) = _
  simp_rw [vertex_factors Γ n]
  exact integral_fintype_prod_eq_prod (vertexKernel Γ n p q)

theorem projected_expansion (p : Indices n) :
    (projected Γ n p : Space E) = ∑ q, magneticProjector Γ n p q • mode n q := by
  let c : ℂ := (Real.sqrt (∏ e, ((n e : ℝ)+1)) : ℝ)
  have hmode (q : Indices n) : mode n q = c • embed (net n q) := rfl
  change Γ.gaussSpace.starProjection (mode n p) = _
  simp_rw [hmode]
  rw [map_smul,Γ.gauss_projector_toLp]
  have e : Γ.gaussMean (net n p) = ∑ q, magneticProjector Γ n p q • net n q := by
    ext a; simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,vertexAmps]
    exact gauss_network Γ n p a
  rw [e,map_sum,Finset.smul_sum]
  exact sum_congr rfl (fun q _ => by rw [map_smul,smul_comm])

/-- Synthesis in the orthonormal raw mode block. -/
def synthesis : (Indices n→ℂ) →ₗ[ℂ] Space E where
  toFun c := ∑ p, c p • mode n p
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' z c := by simp [Finset.smul_sum,smul_smul]

theorem component (c : Indices n→ℂ) (i : Indices n) :
    inner ℂ (mode n i) (synthesis n c) = c i := by
  change inner ℂ _ (∑ p, c p • mode n p) = _
  rw [inner_sum]; simp [inner_smul_right,orthonormal_iff_ite.mp (orthonormal n)]
theorem faithful : Function.Injective (synthesis n) := by
  intro x y h; funext i
  rw [← component n x i,← component n y i,h]

def projectedMap : (Indices n→ℂ) →ₗ[ℂ] Γ.gaussSpace :=
  Γ.gaussSpace.orthogonalProjectionOnto.toLinearMap.comp (synthesis n)
theorem projected_apply (c : Indices n→ℂ) : projectedMap Γ n c = ∑ p, c p • projected Γ n p := by
  change Γ.gaussSpace.orthogonalProjectionOnto (∑ p, c p • mode n p) = _
  simp [projected]
theorem actual_range : (projectedMap Γ n).range=sector Γ n := by
  apply le_antisymm
  · rintro _ ⟨c,rfl⟩; rw [projected_apply]
    exact (sector Γ n).sum_mem (fun p _ => (sector Γ n).smul_mem _ (Submodule.subset_span ⟨p,rfl⟩))
  · apply Submodule.span_le.mpr; rintro _ ⟨p,rfl⟩
    exact ⟨Pi.single p 1,by rw [projected_apply]; simp [Pi.single_apply]⟩

theorem transpose_action : Γ.gaussSpace.subtype.comp (projectedMap Γ n) =
    (synthesis n).comp (magneticProjector Γ n)ᵀ.mulVecLin := by
  apply LinearMap.ext; intro c
  change ((projectedMap Γ n c:Γ.gaussSpace):Space E) = _
  rw [projected_apply,Submodule.coe_sum]
  simp only [Submodule.coe_smul_of_tower,projected_expansion,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  change (∑ i, ∑ j, _ • mode n i) = ∑ i, ((magneticProjector Γ n)ᵀ *ᵥ c) i • mode n i
  apply sum_congr rfl; intro i _
  rw [← Finset.sum_smul]
  congr 1; apply sum_congr rfl; intro j _; apply mul_comm

theorem dimension : Module.finrank ℂ (sector Γ n) = Module.finrank ℂ (magneticFixed Γ n) := by
  let A := magneticProjector Γ n
  calc
    _ = Module.finrank ℂ ((sector Γ n).map Γ.gaussSpace.subtype) := (Submodule.finrank_map_subtype_eq _ _).symm
    _ = Module.finrank ℂ (Aᵀ.mulVecLin.range.map (synthesis n)) := by
      rw [← actual_range,← LinearMap.range_comp,transpose_action,LinearMap.range_comp]
    _ = Module.finrank ℂ Aᵀ.mulVecLin.range := (Submodule.equivMapOfInjective _ (faithful n) _).symm.finrank_eq
    _ = A.rank := by rw [Matrix.finrank_range_mulVecLin,Matrix.rank_transpose]
    _ = _ := by rw [← Matrix.finrank_range_mulVecLin]; change Module.finrank ℂ (magneticProjector Γ n).mulVecLin.range = _; rw [(magnetic_isProj Γ n).range]

#print axioms projected_expansion
#print axioms transpose_action
#print axioms dimension
end LQG.Kinematics.Graph.Spin.Block
