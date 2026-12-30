import LQG.SpinFoam.ProjectivePropagator
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecificLimits.Basic

/-! The genuine ten triangular wedges of a Lorentzian four-simplex.
This is the exponential part of the vertex integrand, not its integral. -/
namespace LQG.SpinFoam
open Complex Filter
open scoped BigOperators Topology
noncomputable section

abbrev Tet := Fin 5
abbrev Face := {a : Tet × Tet // a.1 < a.2}
instance : Fintype Face := inferInstanceAs (Fintype {a : Tet × Tet // a.1 < a.2})
theorem face_count : Fintype.card Face = 10 := by decide

structure VertexDatum where
  frame : Tet → Frame
  z : Face → Spinor
  nonzero : ∀ f, z f ≠ (0,0)
  front : Face → Spinor
  back : Face → Spinor
  unitFront : ∀ f, sizeSq (front f) = 1
  unitBack : ∀ f, sizeSq (back f) = 1
  twoSpin : Face → ℕ

def faceRatio (D : VertexDatum) (f : Face) : ℝ :=
  lorentzRatio (D.frame f.val.1) (D.frame f.val.2) (D.z f) (D.front f) (D.back f)

def aligned (D : VertexDatum) (f : Face) : Prop :=
  (∃ c, D.front f = scale c (transport (D.frame f.val.1) (D.z f))) ∧
  (∃ d, antipode (D.back f) = scale d (transport (D.frame f.val.2) (D.z f)))

theorem faceRatio_nonneg (D : VertexDatum) (f : Face) : 0 ≤ faceRatio D f :=
  mul_nonneg (projection_nonneg ..) (projection_nonneg ..)

theorem faceRatio_le_one (D : VertexDatum) (f : Face) : faceRatio D f ≤ 1 :=
  wedgeRatio_le_one (transport_ne_zero _ (D.nonzero f)) (transport_ne_zero _ (D.nonzero f))
    (D.unitFront f) (D.unitBack f)
theorem faceRatio_saturated (D : VertexDatum) (f : Face) :
    faceRatio D f = 1 ↔ aligned D f :=
  saturated_iff_aligned _ _ (D.nonzero f) (D.unitFront f) (D.unitBack f)

/-- Integer λ scales all representation labels simultaneously. -/
def vertexKernel (γ : ℝ) (D : VertexDatum) (multiplier : ℕ) : ℂ :=
  ∏ f, eprlIntegrand γ (D.twoSpin f * multiplier) (D.frame f.val.1) (D.frame f.val.2)
    (D.z f) (D.front f) (D.back f)
def rate (D : VertexDatum) := ∏ f, (faceRatio D f) ^ (D.twoSpin f)

theorem vertexScaling (γ : ℝ) (D : VertexDatum) (multiplier : ℕ) :
    normSq (vertexKernel γ D multiplier) = (rate D) ^ multiplier := by
  unfold vertexKernel rate
  rw [map_prod,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro f _
  rw [eprlIntegrand_normSq, pow_mul]
  rfl

theorem rate_bounds (D : VertexDatum) : 0 ≤ rate D ∧ rate D ≤ 1 :=
  ⟨Finset.prod_nonneg fun f _ => pow_nonneg (faceRatio_nonneg D f) _,
   Finset.prod_le_one₀ (fun f _ => pow_nonneg (faceRatio_nonneg D f) _)
     (fun f _ => pow_le_one₀ (faceRatio_nonneg D f) (faceRatio_le_one D f))⟩

/-- Faces carrying the trivial spin impose no alignment, unlike every spin > 0. -/
theorem rate_eq_one (D : VertexDatum) : rate D = 1 ↔ ∀ f, D.twoSpin f ≠ 0 → aligned D f := by
  constructor
  · intro H f hf
    have bound : rate D ≤ (faceRatio D f)^(D.twoSpin f) := by
      simpa [rate] using (Finset.prod_le_prod_of_subset_of_le_one₀
        (f := fun i => (faceRatio D i) ^ (D.twoSpin i)) (Finset.subset_univ {f})
        (fun i _ => pow_nonneg (faceRatio_nonneg D i) _)
        (fun i _ _ => pow_le_one₀ (faceRatio_nonneg D i) (faceRatio_le_one D i)))
    rw [H] at bound
    exact (faceRatio_saturated D f).mp
      ((pow_eq_one_iff_of_nonneg (faceRatio_nonneg D f) hf).mp
        (le_antisymm (pow_le_one₀ (faceRatio_nonneg D f) (faceRatio_le_one D f)) bound))
  · intro H
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : D.twoSpin i = 0
    · simp [hi]
    · rw [(faceRatio_saturated D i).mpr (H i hi), one_pow]

/-- Strict pointwise suppression away from the real-part maximum.
This does not interchange λ→∞ and a noncompact group integral. -/
theorem offAlignment_decay (γ : ℝ) (D : VertexDatum)
    (miss : ∃ f, D.twoSpin f ≠ 0 ∧ ¬ aligned D f) :
    Tendsto (fun n : ℕ => normSq (vertexKernel γ D n)) atTop (𝓝 0) := by
  obtain ⟨f,hf,ha⟩ := miss
  have hne : rate D ≠ 1 := fun h => ha ((rate_eq_one D).mp h f hf)
  simp only [vertexScaling]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (rate_bounds D).1
    (lt_of_le_of_ne (rate_bounds D).2 hne)

#print axioms face_count
#print axioms vertexScaling
#print axioms rate_eq_one
#print axioms offAlignment_decay
end
end LQG.SpinFoam
