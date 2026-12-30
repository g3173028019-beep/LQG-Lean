import LQG.Kinematics.HaarRefinement
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! On a fixed finite graph the *actual* fundamental edge matrix entries,
their conjugates, and polynomial combinations are uniformly dense. This proves
a total family, not the irreducible spin-network orthogonality theorem. -/
noncomputable section
namespace LQG.Kinematics.Graph
open MeasureTheory
variable (E : Type*) [Fintype E]

def edgeEntry (e : E) (i j : Fin 2) : C(E → SU2, ℂ) where
  toFun a := (a e).val i j
  continuous_toFun := (continuous_subtypeVal.comp (continuous_apply e)).matrix_elem i j

def generators : Set C(E → SU2, ℂ) := {f | ∃ e i j, f = edgeEntry E e i j}

def cylindricalPolynomial : StarSubalgebra ℂ C(E → SU2, ℂ) :=
  StarAlgebra.adjoin ℂ (generators E)

omit [Fintype E] in
theorem entry_mem (e : E) (i j : Fin 2) :
    edgeEntry E e i j ∈ cylindricalPolynomial E :=
  StarAlgebra.subset_adjoin ℂ _ ⟨e, i, j, rfl⟩

theorem polynomial_separates : (cylindricalPolynomial E).SeparatesPoints := by
  intro A B hne
  have sep : ∃ e i j, (A e).val i j ≠ (B e).val i j := by
    by_contra! H
    apply hne
    funext e
    exact Subtype.ext (Matrix.ext (H e))
  obtain ⟨e,i,j,h⟩ := sep
  exact ⟨_, ⟨edgeEntry E e i j, entry_mem E e i j, rfl⟩, h⟩

theorem polynomial_closure : (cylindricalPolynomial E).topologicalClosure = ⊤ :=
  ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ (polynomial_separates E)

theorem polynomial_dense : Dense (cylindricalPolynomial E : Set C(E → SU2, ℂ)) := by
  rw [dense_iff_closure_eq, ← StarSubalgebra.topologicalClosure_coe, polynomial_closure]
  rfl

instance graphProbability : IsProbabilityMeasure (graphHaar E) := by
  unfold graphHaar
  infer_instance

/-- The same polynomials form a total family in the graph kinematical Hilbert
space with its actual non-discrete Haar probability. -/
theorem graph_polynomial_L2_total :
    DenseRange (fun p : cylindricalPolynomial E =>
      (ContinuousMap.toLp 2 (graphHaar E) ℂ (p : C(E → SU2, ℂ)) : Lp ℂ 2 (graphHaar E))) := by
  exact (ContinuousMap.toLp_denseRange (p := 2) ℂ (graphHaar E) ℂ (by simp)).comp
    (polynomial_dense E).denseRange_subtypeVal (ContinuousMap.toLp _ _ ℂ).continuous

#print axioms polynomial_closure
#print axioms graph_polynomial_L2_total
end LQG.Kinematics.Graph
