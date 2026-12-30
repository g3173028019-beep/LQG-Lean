import LQG.Kinematics.RepairHilbertGraphInverse
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! Actual Hilbert-space range comparison and the positive square root of
the original inverse sandwich. The bounded square root is obtained from
Mathlib's continuous functional calculus, not assumed. The resulting
unbounded positive operator has its exact squared graph equal to the
inverse of C K C, and its domain equals Ran C. The cumulative time-integral
domain needs a separate invariant-weighted-domain argument. -/
noncomputable section
namespace LQG.Kinematics.HilbertGraphInverse
open scoped InnerProductSpace LinearPMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Dense-range Douglas argument for symmetric injective Hilbert maps.
Extend D C⁻¹ from the exact inverse domain and take the bounded adjoint. -/
theorem symmetric_range_inclusion (C D : H →L[ℂ] H)
    (hC : Symmetric C) (hCi : Function.Injective C) (hD : Symmetric D)
    (a : ℝ) (hb : ∀ x : H, ‖D x‖ ≤ a * ‖C x‖) :
    Set.range D ⊆ Set.range C := by
  let f₀ : (inverseOp C).domain →ₗ[ℂ] H :=
    D.toLinearMap.comp (inverseOp C).toFun
  have h₀ (x : (inverseOp C).domain) : ‖f₀ x‖ ≤ a*‖x‖ := by
    change ‖D (inverseOp C x)‖ ≤ a*‖(x:H)‖
    simpa only [inverse_spec C hCi x] using hb (inverseOp C x)
  let f : (inverseOp C).domain →L[ℂ] H := f₀.mkContinuous a h₀
  let F : H →L[ℂ] H := f.extend (Submodule.subtypeL (inverseOp C).domain)
  have factor (x : H) : F (C x) = D x := by
    let v : (inverseOp C).domain := ⟨C x,(inverse_domain C _).mpr ⟨x,rfl⟩⟩
    have he := ContinuousLinearMap.extend_eq f (e := Submodule.subtypeL (inverseOp C).domain)
      (inverse_dense C hCi hC).denseRange_subtypeVal
      isUniformEmbedding_subtypeVal.isUniformInducing v
    change F (C x) = D (inverseOp C v) at he
    rw [show inverseOp C v=x from inverse_eval C hCi x] at he
    exact he
  rintro x ⟨z,rfl⟩
  refine ⟨F.adjoint z,?_⟩
  apply ext_inner_left ℂ
  intro t
  calc
    inner ℂ t (C (F.adjoint z)) = inner ℂ (C t) (F.adjoint z) :=
      (hC t _).symm
    _ = inner ℂ (F (C t)) z := ContinuousLinearMap.adjoint_inner_right F _ _
    _ = inner ℂ (D t) z := by rw [factor]
    _ = inner ℂ t (D z) := hD t z

theorem symmetric_range_equality (C D : H →L[ℂ] H)
    (hC : Symmetric C) (hCi : Function.Injective C)
    (hD : Symmetric D) (hDi : Function.Injective D)
    (a b : ℝ) (ha : ∀ x : H, ‖D x‖ ≤ a*‖C x‖)
    (hb : ∀ x : H, ‖C x‖ ≤ b*‖D x‖) :
    Set.range D = Set.range C :=
  Set.Subset.antisymm (symmetric_range_inclusion C D hC hCi hD a ha)
    (symmetric_range_inclusion D C hD hDi hC b hb)

def half (C K : H →L[ℂ] H) : H →L[ℂ] H := CFC.sqrt (sandwich C K)

theorem sandwich_nonneg (C K : H →L[ℂ] H) (hC : Symmetric C)
    (hK : Symmetric K) (m : ℝ) (hm : 0 ≤ m)
    (hKm : ∀ x : H, m*‖x‖^2 ≤ (inner ℂ x (K x)).re) :
    0 ≤ sandwich C K := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  refine ⟨sandwich_symmetric C K hC hK,?_⟩
  intro x
  change 0 ≤ (inner ℂ (sandwich C K x) x).re
  rw [sandwich_symmetric C K hC hK x x,sandwich_form C K hC]
  exact (mul_nonneg hm (sq_nonneg _)).trans (hKm _)

theorem half_symmetric (C K : H →L[ℂ] H) : Symmetric (half C K) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (sandwich C K))).inner_left_eq_inner_right

theorem half_positive (C K : H →L[ℂ] H) : Positive (half C K) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (sandwich C K))).re_inner_nonneg_right

theorem half_square (C K : H →L[ℂ] H) (hJ : 0 ≤ sandwich C K) (x : H) :
    half C K (half C K x) = sandwich C K x := by
  exact congrArg (fun T : H →L[ℂ] H => T x) (CFC.sqrt_mul_sqrt_self (sandwich C K) hJ)

theorem half_injective (C K : H →L[ℂ] H) (hJ : 0 ≤ sandwich C K)
    (hI : Function.Injective (sandwich C K)) :
    Function.Injective (half C K) := by
  intro x y h
  apply hI
  rw [← half_square C K hJ x,← half_square C K hJ y,h]

theorem half_norm_sq (C K : H →L[ℂ] H) (hJ : 0 ≤ sandwich C K) (x : H) :
    ‖half C K x‖^2 = (inner ℂ x (sandwich C K x)).re := by
  rw [← half_square C K hJ x, ← half_symmetric C K x (half C K x)]
  exact (inner_self_eq_norm_sq (𝕜:=ℂ) (half C K x)).symm

theorem half_range (C K : H →L[ℂ] H) (hC : Symmetric C)
    (hCi : Function.Injective C) (hK : Symmetric K)
    (m M : ℝ) (hm : 0 < m) (hM : 0 ≤ M)
    (hKm : ∀ x : H, m*‖x‖^2 ≤ (inner ℂ x (K x)).re)
    (hKM : ∀ x : H, (inner ℂ x (K x)).re ≤ M*‖x‖^2) :
    Set.range (half C K) = Set.range C := by
  have hJ := sandwich_nonneg C K hC hK m hm.le hKm
  have hI := sandwich_injective C K hCi (injective_of_coercive K m hm hKm)
  apply symmetric_range_equality C (half C K) hC hCi (half_symmetric C K)
    (half_injective C K hJ hI) (Real.sqrt M) (Real.sqrt m)⁻¹
  · intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt hM,half_norm_sq C K hJ]
    exact (sandwich_bounds C K hC m M hKm hKM x).2
  · intro x
    have hx : Real.sqrt m*‖C x‖ ≤ ‖half C K x‖ := by
      apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
      rw [mul_pow,Real.sq_sqrt hm.le,half_norm_sq C K hJ]
      exact (sandwich_bounds C K hC m M hKm hKM x).1
    calc
      ‖C x‖ = (Real.sqrt m)⁻¹*(Real.sqrt m*‖C x‖) := by
        rw [← mul_assoc,inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hm)),one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- The actual unbounded half-rate, not merely a scalar square root. -/
def halfRate (C K : H →L[ℂ] H) : H →ₗ.[ℂ] H := inverseOp (half C K)

/-- Exact domain of the positive square root of the inverse rate, under
the actual two-sided bounded form comparison for K. -/
theorem halfRate_domain (C K : H →L[ℂ] H) (hC : Symmetric C)
    (hCi : Function.Injective C) (hK : Symmetric K)
    (m M : ℝ) (hm : 0 < m) (hM : 0 ≤ M)
    (hKm : ∀ x : H, m*‖x‖^2 ≤ (inner ℂ x (K x)).re)
    (hKM : ∀ x : H, (inner ℂ x (K x)).re ≤ M*‖x‖^2) (x : H) :
    x ∈ (halfRate C K).domain ↔ ∃ v : H, C v = x := by
  rw [halfRate,inverse_domain]
  change x ∈ Set.range (half C K) ↔ x ∈ Set.range C
  rw [half_range C K hC hCi hK m M hm hM hKm hKM]

theorem halfRate_selfadjoint (C K : H →L[ℂ] H) (hJ : 0 ≤ sandwich C K)
    (hI : Function.Injective (sandwich C K)) : IsSelfAdjoint (halfRate C K) :=
  inverse_selfadjoint _ (half_injective C K hJ hI) (half_symmetric C K)

theorem halfRate_nonnegative (C K : H →L[ℂ] H) (hJ : 0 ≤ sandwich C K)
    (hI : Function.Injective (sandwich C K)) (x : (halfRate C K).domain) :
    0 ≤ (inner ℂ (x:H) (halfRate C K x)).re :=
  inverse_positive _ (half_injective C K hJ hI) (half_symmetric C K) (half_positive C K) x

/-- Composition of the unbounded half-rate with itself has exactly the
original rate graph, including the domain of composition. -/
theorem halfRate_square_graph (C K : H →L[ℂ] H) (hJ : 0 ≤ sandwich C K)
    (hI : Function.Injective (sandwich C K)) (x y : H) :
    (x,y) ∈ (inverseOp (sandwich C K)).graph ↔
    ∃ u : H, (x,u) ∈ (halfRate C K).graph ∧ (u,y) ∈ (halfRate C K).graph := by
  rw [inverse_graph _ hI,mem_inverseGraph]
  simp only [halfRate,inverse_graph _ (half_injective C K hJ hI),mem_inverseGraph]
  constructor
  · intro h
    exact ⟨half C K y,(half_square C K hJ y).trans h,rfl⟩
  · rintro ⟨u,hx,hy⟩
    rw [← half_square C K hJ y,hy,hx]

#print axioms symmetric_range_inclusion
#print axioms half_norm_sq
#print axioms half_range
#print axioms halfRate_domain
#print axioms halfRate_selfadjoint
#print axioms halfRate_nonnegative
#print axioms halfRate_square_graph
end LQG.Kinematics.HilbertGraphInverse
