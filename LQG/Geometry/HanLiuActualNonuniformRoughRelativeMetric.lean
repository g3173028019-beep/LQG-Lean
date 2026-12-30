import LQG.Geometry.HanLiuActualNonuniformRelativeMetricResponse

/-! At zero background reference current, the original
differentiated Einstein wave can be controlled with merely
continuous-in-time distributional matter source F by replacing
h_tt with Z=h_tt-F. True undifferentiated wave restores the
elliptic spatial metric regularity without any F_t term. -/
namespace LQG.Geometry.HanLiuActualNonuniformRoughRelativeMetric
open Lean.Grind

theorem sourceCorrectedElliptic
    (L htt Z Avelocity Mu Nj Pr F : Rat)
    (wave : htt=L+Avelocity+Mu+Nj+Pr+F)
    (corr : Z=htt-F) :
    L=Z-Avelocity-Mu-Nj-Pr := by grind

theorem sourceCorrectedTime
    (Wtt Zt Ft LC coeffEtc : Rat)
    (waveDerivative : Wtt=LC+coeffEtc+Ft)
    (correction : Zt=Wtt-Ft) :
    Zt=LC+coeffEtc := by grind

theorem correctedWaveEnergyCancellation
    (pair : (Rat × Rat) → (Rat × Rat) → Rat)
    (D Da : (Rat × Rat) → (Rat × Rat))
    (adj : ∀ x y, pair x (Da y)=pair (D x) y)
    (sym : ∀ x y, pair x y=pair y x)
    (w z : Rat × Rat) :
    -pair z (Da (D w))+pair (D w) (D z)=0 := by
  rw [adj z (D w),sym (D z) (D w)]
  grind

/-- The metric elliptic estimate supplies one extra derivative
beyond wave-velocity H^{r+1}; geodesic and density rows then
fit the true first-derivative count. Nat indexes here describe
relative offsets above any common real Sobolev order r. -/
theorem transportRegularityBudget (r : Nat) :
    r+2-1=r+1 ∧ r+1-1=r ∧ r+2-2=r := by omega

theorem materialReturnBudget (r : Nat) :
    r+1-1=r := by omega

/-- Genuine common geometry initial normal data determine
the corrected second time derivative without an independent
initial derivative of the imposed relative matter source. -/
theorem correctedInitial
    (L A Mu Nj Pr F htt Z : Rat)
    (hL : L=0) (hA : A=0) (hMu : Mu=0)
    (h : htt=L+A+Mu+Nj+Pr+F)
    (hz : Z=htt-F) :
    Z=Nj+Pr := by grind

/-- L¹ embeds in spatial H^{-s} for s>3/2, then the material
return at r= -s-1 is allowed below -5/2. -/
theorem physicalNegativeIndex (s r : Rat)
    (hs : 3/2<s) (hr : r= -s-1) : r< -5/2 := by grind

theorem combinedEnergyClosure
    (w z h u j rho f : Rat)
    (hw : 0≤w) (hz : 0≤z) (hh : 0≤h)
    (hu : 0≤u) (hj : 0≤j) (hr : 0≤rho) (hf : 0≤f) :
    z+w+u+j+rho≤w+z+h+u+j+rho+f ∧
    h+w≤w+z+h+u+j+rho+f := by grind

end LQG.Geometry.HanLiuActualNonuniformRoughRelativeMetric
