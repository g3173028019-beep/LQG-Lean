import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Spectral density at zero of the actual scalar constraint
In a positive spectral mode of Θ_TR with ω²=12πG k² the quadratic
constraint acts on scalar Fourier momentum by p²−ω².  A normalized
window on this multiplication operator is an ordinary spectral projector,
not a symbolic Dirac delta.  The Jacobian below is for the quadratic
constraint; the paper's deparametrized positive-frequency constraint
ω−p has a different density.  Fourier group-volume normalization 2π
is omitted from both.  No claim about the spatial spectral measure. -/
namespace LQG.Phenomenology.ThiemannRigging
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def lo (ω t : ℝ) : ℝ := √(ω^2-t)
def hi (ω t : ℝ) : ℝ := √(ω^2+t)

theorem positive_window {ω t p : ℝ} (ht : 0≤t) (hc : t<ω^2) (hp : 0≤p) :
    |p^2-ω^2| ≤ t ↔ lo ω t ≤ p ∧ p ≤ hi ω t := by
  rw [abs_le,lo,hi,Real.sqrt_le_iff,Real.le_sqrt hp (by positivity)]
  constructor
  · rintro ⟨a,b⟩;exact ⟨⟨hp,by linarith⟩,by linarith⟩
  · rintro ⟨⟨_,a⟩,b⟩;exact ⟨by linarith,by linarith⟩

theorem negative_window {ω t p : ℝ} (ht : 0≤t) (hc : t<ω^2) (hp : p≤0) :
    |p^2-ω^2| ≤ t ↔ -hi ω t ≤ p ∧ p ≤ -lo ω t := by
  have H:=positive_window (p:=-p) ht hc (neg_nonneg.mpr hp)
  rw [neg_sq] at H
  exact H.trans ⟨fun ⟨a,b⟩=>⟨by linarith,by linarith⟩,fun ⟨a,b⟩=>⟨by linarith,by linarith⟩⟩

/-- Without any assumed description of the negative spectrum: every
negative spectral value is excluded by all sufficiently narrow projectors. -/
theorem no_negative_shell {E t : ℝ} (h : t < -E) (p:ℝ) :
    ¬ |p^2-E| ≤ t :=by
  exact not_le.mpr ((by nlinarith [sq_nonneg p] : t < p^2-E).trans_le (le_abs_self _))

def signedWindow (F : ℝ→ℂ) (ω t : ℝ) : ℂ :=
  (∫ p in lo ω t..hi ω t, F p) + ∫ p in -hi ω t..-lo ω t, F p

theorem fold_window (F : ℝ→ℂ) (hF : Continuous F) (ω t : ℝ) :
    signedWindow F ω t = ∫ p in lo ω t..hi ω t, F p+F (-p) := by
  rw [signedWindow,←intervalIntegral.integral_comp_neg F,
    intervalIntegral.integral_add (hF.intervalIntegrable _ _)
       ((hF.comp continuous_neg).intervalIntegrable _ _)]
  rfl

def spectralBucket (F : ℝ→ℂ) (ω t : ℝ) : ℂ :=
  (2:ℝ)⁻¹ • (t⁻¹ • signedWindow F ω t)

theorem window_derivative (F : ℝ→ℂ) (hF : Continuous F) {ω : ℝ} (hω : 0<ω) :
    HasDerivAt (signedWindow F ω) (ω⁻¹ • (F ω+F (-ω))) 0 := by
  let g := fun p:ℝ => F p+F (-p)
  let P := fun u:ℝ => ∫ p in (0:ℝ)..u, g p
  have G : Continuous g := hF.add (hF.comp continuous_neg)
  have D : HasDerivAt P (g ω) ω := intervalIntegral.integral_hasDerivAt_right
    (G.intervalIntegrable _ _) G.aestronglyMeasurable.stronglyMeasurableAtFilter G.continuousAt
  have S : √(ω^2)=ω := Real.sqrt_sq hω.le
  have dH : HasDerivAt (hi ω) (1/(2*ω)) 0 := by
    simpa [hi,S] using (((hasDerivAt_id (0:ℝ)).const_add (ω^2)).sqrt
      (show ω^2+id (0:ℝ)≠0 by simpa using (pow_ne_zero 2 hω.ne')))
  have dL : HasDerivAt (lo ω) (-1/(2*ω)) 0 := by
    simpa [lo,S] using (((hasDerivAt_id (0:ℝ)).const_sub (ω^2)).sqrt
      (show ω^2-id (0:ℝ)≠0 by simpa using (pow_ne_zero 2 hω.ne')))
  have A := D.scomp_of_eq 0 dH (by simp [hi,S])
  have B := D.scomp_of_eq 0 dL (by simp [lo,S])
  have eqn : signedWindow F ω = fun t => P (hi ω t)-P (lo ω t) := by
    funext t;rw [fold_window F hF];symm
    exact intervalIntegral.integral_interval_sub_left (G.intervalIntegrable _ _) (G.intervalIntegrable _ _)
  rw [eqn]
  convert A.sub B using 1
  rw [←sub_smul];congr 1;ring

/-- Both orientations count, each with the Jacobian 1/(2ω). -/
theorem positive_energy_rigging (F : ℝ→ℂ) (hF : Continuous F) {ω:ℝ} (hω : 0<ω) :
    Tendsto (spectralBucket F ω) (𝓝[>] 0) (𝓝 ((2*ω)⁻¹ • (F ω+F (-ω)))) :=by
  have h: Tendsto (fun t:ℝ => t⁻¹ • signedWindow F ω t) (𝓝[>] 0)
      (𝓝 (ω⁻¹ • (F ω+F (-ω)))) := by
    simpa [signedWindow,lo,hi] using (window_derivative F hF hω).tendsto_slope_zero_right
  simpa [spectralBucket,smul_smul,mul_inv_rev,mul_comm] using h.const_smul ((2:ℝ)⁻¹)

end
end LQG.Phenomenology.ThiemannRigging
#print axioms LQG.Phenomenology.ThiemannRigging.positive_energy_rigging
