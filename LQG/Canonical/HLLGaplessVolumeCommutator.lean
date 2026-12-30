import LQG.Canonical.HLLHalfHolderIntegral
import LQG.Canonical.HLLRectangularResolventDifference
import LQG.Geometry.ActualVolume
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Rectangular gapless AL estimate, a direct translation of the
resolvent calculation in canonical-dust-vector-operator-closure.
The only spectral input is the ordinary single Hermitian matrix
functional calculus integral representation, not a Hölder inequality
or any model-side estimate. -/
namespace LQG.Canonical.HLLGaplessVolumeCommutator
open MeasureTheory Set ContinuousLinearMap
open HLLRectangularResolventDifference HLLHalfHolderIntegral
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open scoped Matrix InnerProductSpace
noncomputable section
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

structure IntegralRepresentation (A VA : H→L[ℂ] H) (c : ℝ) where
  shifts : ∀ t : ℝ, 0<t → ShiftPair A t
  contraction : ∀ t ht, ‖F A t (shifts t ht)‖≤1
  integrand : ℝ → H→L[ℂ] H
  value : ∀ t ht, integrand t=t^(-(1/2:ℝ)) • F A t (shifts t ht)
  integrable : IntegrableOn integrand (Ioi (0:ℝ))
  integral_eq : VA=c • ∫ t in Ioi (0:ℝ),integrand t

theorem gapless (A VA : K→L[ℂ] K) (B VB : H→L[ℂ] H) (X : H→L[ℂ] K)
    (c : ℝ) (hc : 0≤c) (a : IntegralRepresentation A VA c) (b : IntegralRepresentation B VB c) :
    ‖VA.comp X-X.comp VB‖ ≤ (6*c)*Real.sqrt (‖X‖*‖A.comp X-X.comp B‖) := by
  let L : (K→L[ℂ] K)→L[ℂ] (H→L[ℂ] K) := (compL ℂ H K K).flip X
  let R : (H→L[ℂ] H)→L[ℂ] (H→L[ℂ] K) := compL ℂ H H K X
  let f : ℝ→H→L[ℂ] K := fun t=>L (a.integrand t)-R (b.integrand t)
  have hf₁ : IntegrableOn (fun t=>L (a.integrand t)) (Ioi (0:ℝ)) := L.integrable_comp a.integrable
  have hf₂ : IntegrableOn (fun t=>R (b.integrand t)) (Ioi (0:ℝ)) := R.integrable_comp b.integrable
  have hf : IntegrableOn f (Ioi (0:ℝ)) := hf₁.sub hf₂
  have hf' (t : ℝ) (ht : 0<t) :
      f t=t^(-(1/2:ℝ)) • ((F A t (a.shifts t ht)).comp X-X.comp (F B t (b.shifts t ht))) := by
    dsimp only [f,L,R]
    rw [a.value t ht,b.value t ht]
    ext u
    simp [smul_sub,map_smul]
  have hI : VA.comp X-X.comp VB=c • ∫ t in Ioi (0:ℝ),f t := by
    change L VA-R VB=_
    rw [a.integral_eq,b.integral_eq,show (∫ t in Ioi (0:ℝ),f t) = _ from integral_sub hf₁ hf₂]
    rw [L.integral_comp_comm a.integrable,R.integral_comp_comm b.integrable]
    simp [smul_sub,map_smul]
  let x := ‖X‖
  let d := ‖A.comp X-X.comp B‖
  have hx : 0≤x := norm_nonneg _
  have hd : 0≤d := norm_nonneg _
  have hbnd (t : ℝ) (ht : 0<t) :
      ‖f t‖≤t^(-(1/2:ℝ))*min (2*x) (d/t) := by
    rw [hf' t ht,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    exact mul_le_mul_of_nonneg_left (F_norm_min A B X t ht _ _
      (a.contraction t ht) (b.contraction t ht)) (Real.rpow_nonneg ht.le _)
  have hlow (t : ℝ) (ht : 0<t) : ‖f t‖≤2*x*t^(-(1/2:ℝ)) := by
    calc
      _≤t^(-(1/2:ℝ))*min (2*x) (d/t) := hbnd t ht
      _≤t^(-(1/2:ℝ))*(2*x) := mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg ht.le _)
      _=_ := by ring
  have hhigh (t : ℝ) (ht : 0<t) : ‖f t‖≤d*t^(-(3/2:ℝ)) := by
    calc
      _≤t^(-(1/2:ℝ))*min (2*x) (d/t) := hbnd t ht
      _≤t^(-(1/2:ℝ))*(d/t) := mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg ht.le _)
      _=_ := by
        rw [show -(3/2:ℝ)=-(1/2:ℝ)+(-1) by norm_num,Real.rpow_add ht,Real.rpow_neg_one]
        ring
  have hz (h : x=0 ∨ d=0) : (∫ t in Ioi (0:ℝ),f t)=0 := by
    have hzero (t : ℝ) (ht : 0<t) : f t=0 := by
      apply norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
      rcases h with h|h
      · simpa [h] using hlow t ht
      · simpa [h] using hhigh t ht
    rw [show (∫ t in Ioi (0:ℝ),f t) = ∫ t in Ioi (0:ℝ),(0:H→L[ℂ] K) from
      integral_congr_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hzero t ht)]
    simp
  rw [hI,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
  change c*‖∫ t in Ioi (0:ℝ),f t‖ ≤ (6*c)*Real.sqrt (x*d)
  have hbound : ‖∫ t in Ioi (0:ℝ),f t‖≤6*Real.sqrt (x*d) := by
    by_cases hxp : 0<x
    · by_cases hdp : 0<d
      · exact split_majorant f hf x d hxp hdp hlow hhigh
      · have hd0 : d=0 := le_antisymm (le_of_not_gt hdp) hd
        simp [hz (Or.inr hd0),hd0]
    · have hx0 : x=0 := le_antisymm (le_of_not_gt hxp) hx
      simp [hz (Or.inl hx0),hx0]
  calc
    _≤c*(6*Real.sqrt (x*d)) := mul_le_mul_of_nonneg_left hbound hc
    _=_ := by ring

/-- Ordinary Hermitian spectral integral theorem applied independently
to square roots on finite matrices. Its scalar identity is
sqrt(|r|)=c ∫ t^-1/2 r²/(t²+r²)dt. No bound involving X is assumed. -/
def FiniteHermitianIntegral (κ c : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℂ),
    Q.IsHermitian →
      Nonempty (IntegralRepresentation
        (Matrix.toEuclideanCLM (𝕜:=ℂ) Q)
        (Matrix.toEuclideanCLM (𝕜:=ℂ) (cfc (shape κ) Q)) c)

theorem actual_AL_rectangular (κ c : ℝ) (hc : 0≤c) (spectral : FiniteHermitianIntegral κ c)
    {E E' : Type} [Fintype E] [LinearOrder E] [Fintype E'] [LinearOrder E']
    (n : E→ℕ) (m : E'→ℕ)
    (T : E→LQG.Geometry.FluxTetrahedron.V) (S : E'→LQG.Geometry.FluxTetrahedron.V)
    (X : EuclideanSpace ℂ (SpinBasis m)→L[ℂ] EuclideanSpace ℂ (SpinBasis n)) :
    ‖(Matrix.toEuclideanCLM (𝕜:=ℂ) (Vop κ n T)).comp X-X.comp (Matrix.toEuclideanCLM (𝕜:=ℂ) (Vop κ m S))‖
      ≤ 6*c*Real.sqrt (‖X‖*‖(Matrix.toEuclideanCLM (𝕜:=ℂ) (actualQ n T)).comp X-
          X.comp (Matrix.toEuclideanCLM (𝕜:=ℂ) (actualQ m S))‖) := by
  obtain ⟨a⟩ := spectral (SpinBasis n) (actualQ n T) (herm n T)
  obtain ⟨b⟩ := spectral (SpinBasis m) (actualQ m S) (herm m S)
  exact gapless _ _ _ _ X c hc a b

#print axioms gapless
#print axioms actual_AL_rectangular
end
end LQG.Canonical.HLLGaplessVolumeCommutator
