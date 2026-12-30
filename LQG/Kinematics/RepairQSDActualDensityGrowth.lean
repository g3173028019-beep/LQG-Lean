import LQG.Kinematics.RepairALFourRayNorm
import LQG.Kinematics.RepairQSDRawInnerKGrowth
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! Actual original density wings at zero volume and the safe J^7
grade-block bound. No smoothing or inverse-volume operation is used
for the original QSD scalar density. -/
noncomputable section
namespace LQG.Kinematics.ALFourRay.RawGrowth
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume LQG.Geometry.FluxTetrahedron
open LQG.Canonical.HLLActualFluxNorm
open Matrix ContinuousLinearMap
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {E F:Type} [Fintype E] [LinearOrder E] [Fintype F] [LinearOrder F]

def actualWing (κ:ℝ) (n:E→ℕ) (T:E→V) : magnetic n→L[ℂ]magnetic n :=
  Matrix.toEuclideanCLM (𝕜:=ℂ) (CFC.sqrt (Vop κ n T))

/-- Unclamped actual AL volume bound on all original microscopic
histories belonging to the four-ray chart. -/
theorem actualMagV_norm (κ:ℝ) (hκ:0≤κ) (n:E→ℕ) (r:E→Fin 4) (τ:Fin 4→V)
    (J:ℝ) (hJ:spinBudget n≤J) (hJ₁:1≤J) :
    ‖magV κ n (τ∘r)‖≤Real.sqrt (3*κ^3)*J^2 := by
  have hJ₀ : 0≤J := by linarith
  have hQ : ‖actualQ n (τ∘r)‖≤24*J^3 := actualCub_norm n r τ J hJ hJ₀
  have hV : ‖Vop κ n (τ∘r)‖≤Real.sqrt (κ^3*‖actualQ n (τ∘r)‖/8) := by
    unfold Vop
    apply norm_cfc_le (Real.sqrt_nonneg _)
    intro x hx
    unfold shape
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    have hh := spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_eq_abs] at hh
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (pow_nonneg hκ _)) (by norm_num)
  change ‖Vop κ n (τ∘r)‖≤_
  calc
    _≤Real.sqrt (κ^3*‖actualQ n (τ∘r)‖/8) := hV
    _≤Real.sqrt (κ^3*(24*J^3)/8) := Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (pow_nonneg hκ _)) (by norm_num))
    _≤Real.sqrt ((3*κ^3)*(J^2)^2) := by
      apply Real.sqrt_le_sqrt
      have hj : J^3≤J^4 := pow_le_pow_right₀ hJ₁ (by norm_num)
      rw [← pow_mul]
      nlinarith [mul_le_mul_of_nonneg_left hj (show 0≤3*κ^3 by positivity)]
    _=_ := by rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (pow_nonneg hJ₀ _)]

/-- The true positive square-root volume wing acts also on the
zero-volume block and is uniformly at most linear in the genuine
total-spin budget. This is the deliberately safe integer power used
in the prior O(J^7) density proof. -/
theorem actualWing_norm (κ:ℝ) (hκ:0≤κ) (n:E→ℕ) (r:E→Fin 4) (τ:Fin 4→V)
    (J:ℝ) (hJ:spinBudget n≤J) (hJ₁:1≤J) :
    ‖actualWing κ n (τ∘r)‖≤Real.sqrt (Real.sqrt (3*κ^3))*J := by
  have hJ₀ : 0≤J := by linarith
  have h := actualMagV_norm κ hκ n r τ J hJ hJ₁
  change ‖CFC.sqrt (Vop κ n (τ∘r))‖≤_
  rw [CFC.norm_sqrt _ (V_positive κ n (τ∘r))]
  calc
    _≤Real.sqrt (Real.sqrt (3*κ^3)*J^2) := Real.sqrt_le_sqrt h
    _=_ := by rw [Real.sqrt_mul (Real.sqrt_nonneg _),Real.sqrt_sq hJ₀]

def densityBlock (κ:ℝ) (n:E→ℕ) (m:F→ℕ) (T:E→V) (S:F→V)
    (B:magnetic m→L[ℂ]magnetic n) : magnetic m→L[ℂ]magnetic n :=
  (-2:ℂ) • (actualWing κ n T).comp (B.comp (actualWing κ m S))

/-- The exact original density with the actual AL square-root wings
and original bounded local E+T source assembled into B. The J^7 bound
is derived from the physical norm rather than asserted as the
centered-history polynomial hypothesis. -/
theorem actual_density_block_growth (κ:ℝ) (hκ:0≤κ)
    (n:E→ℕ) (m:F→ℕ) (r:E→Fin 4) (s:F→Fin 4) (τ:Fin 4→V)
    (B:magnetic m→L[ℂ]magnetic n) (J C:ℝ)
    (hJ:1≤J) (hC:0≤C) (hn:spinBudget n≤J) (hm:spinBudget m≤J)
    (hB:‖B‖≤C*J^5) :
    ‖densityBlock κ n m (τ∘r) (τ∘s) B‖≤
      2*(Real.sqrt (3*κ^3))*C*J^7 := by
  let W := Real.sqrt (Real.sqrt (3*κ^3))
  have hW : 0≤W := Real.sqrt_nonneg _
  have hJ₀ : 0≤J := by linarith
  have h₁ := actualWing_norm κ hκ n r τ J hn hJ
  have h₂ := actualWing_norm κ hκ m s τ J hm hJ
  unfold densityBlock
  rw [norm_smul,show ‖(-2:ℂ)‖=2 by norm_num]
  calc
    _≤2*(‖actualWing κ n (τ∘r)‖*‖B.comp (actualWing κ m (τ∘s))‖) :=
      mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (by norm_num)
    _≤2*((W*J)*((C*J^5)*(W*J))) := by
      gcongr
      exact (opNorm_comp_le _ _).trans (mul_le_mul hB h₂ (norm_nonneg _) (by positivity))
    _=2*(W^2)*C*J^7 := by ring
    _=_ := by unfold W; rw [Real.sq_sqrt (Real.sqrt_nonneg _)]

#print axioms actualMagV_norm
#print axioms actualWing_norm
#print axioms actual_density_block_growth
end LQG.Kinematics.ALFourRay.RawGrowth
