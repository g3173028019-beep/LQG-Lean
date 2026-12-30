import LQG.Canonical.AOSAngularDynamics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
namespace LQG.Canonical.AOS
noncomputable section
open Real
def powerLaw (a m : ℝ) := a * m ^ (-(1/3) : ℝ)
theorem power_slope {a m : ℝ} (hm : 0<m) :
    HasStrictDerivAt (powerLaw a) (-(powerLaw a m)/(3*m)) m := by
  have h := (Real.hasStrictDerivAt_rpow_const_of_ne hm.ne' (-(1/3):ℝ)).const_mul a
  rw [Real.rpow_sub_one hm.ne'] at h
  convert h using 1 <;> unfold powerLaw <;> ring
theorem power_pos {a m : ℝ} (ha : 0<a) (hm : 0<m) : 0<powerLaw a m :=
  mul_pos ha (Real.rpow_pos_of_pos hm _)
def foldFactor (θ : ℝ) := 2*sin θ+θ*cos θ
theorem power_bracket {a m L θ : ℝ} (γ : ℝ) (ha:0<a) (hm:0<m) (hL:L≠0) (hs:sin θ≠0) :
    bracket (powerLaw a) L (cObs (powerLaw a)) (pObs (powerLaw a) γ L) m θ =
      2*γ*foldFactor θ/(3*sin θ) := by
  have d := (power_pos ha hm).ne'
  rw [dirac_cp γ (power_slope (a:=a) hm).hasDerivAt d hL hs]
  unfold foldFactor;field_simp [hm.ne',d,hs] <;> ring
theorem transition_bracket {a m L : ℝ} (γ : ℝ) (ha:0<a) (hm:0<m) (hL:L≠0) :
    bracket (powerLaw a) L (cObs (powerLaw a)) (pObs (powerLaw a) γ L) m (π/2) = 4*γ/3 := by
  rw [power_bracket γ ha hm hL (by simp)];simp [foldFactor] <;> ring
/-- Positive mass branch: unique minimum of the area radius squared. -/
theorem strict_transition_min (k : ℝ→ℝ) {γ L m θ : ℝ} (hg:0<γ) (hL:0<L) (hm:0<m)
    (hd:0<k m) (hz:0<θ) (hπ:θ<π) (hne:θ≠π/2) : pObs k γ L m (π/2) < pObs k γ L m θ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hz hπ
  have h1 : sin θ < 1 := lt_of_le_of_ne (Real.sin_le_one _) (fun e => hne (by
    apply Real.injOn_cos (x₁:=θ) (x₂:=π/2) ⟨hz.le,hπ.le⟩ ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
    rw [Real.cos_pi_div_two];exact Real.cos_eq_zero_iff_sin_eq.mpr (Or.inl e)))
  simp only [pObs,triad,sin_pi_div_two,div_one]
  exact (lt_div_iff₀ hs).2 (by simpa using mul_lt_mul_of_pos_left h1 (show 0<γ*L*m*k m by positivity))
#print axioms transition_bracket
#print axioms strict_transition_min
end
end LQG.Canonical.AOS
