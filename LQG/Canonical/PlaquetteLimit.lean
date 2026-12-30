import LQG.Canonical.SU2Plaquette
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! The nondegenerate two-regulator net of actual diagonal SU(2) faces
has a classical limit independently of aspect ratio; the same is not true of
the *unshifted* connection at nonzero nπ with fixed regulator. -/
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph.SpinAxis Filter Topology
noncomputable section

def regCurv (ci cj μ ν : ℝ) :=
  projection nz (face nx ny (μ*ci) (ν*cj)) / (μ*ν)

def extendedCurv (ci cj : ℝ) (r : ℝ × ℝ) :=
  ci*cj*(Real.sinc (r.1*ci)*Real.sinc (r.2*cj))

private theorem mul_sinc' (z : ℝ) : z*Real.sinc z=Real.sin z := by
  by_cases hz : z=0
  · simp [hz]
  · rw [Real.sinc_of_ne_zero hz]; field_simp

theorem actual_factorization (ci cj μ ν : ℝ) (hμ : μ≠0) (hν : ν≠0) :
    regCurv ci cj μ ν=extendedCurv ci cj (μ,ν) := by
  rw [regCurv,xy_projection,←mul_sinc' (μ*ci),←mul_sinc' (ν*cj),extendedCurv]
  field_simp

theorem actual_bound (ci cj μ ν : ℝ) (hμ : μ≠0) (hν : ν≠0) :
    |regCurv ci cj μ ν| ≤ |ci*cj| := by
  rw [actual_factorization ci cj μ ν hμ hν,extendedCurv]
  have hs : |Real.sinc (μ*ci)*Real.sinc (ν*cj)| ≤ 1 := by
    rw [abs_mul]
    simpa using (mul_le_mul (Real.abs_sinc_le_one (μ*ci)) (Real.abs_sinc_le_one (ν*cj))
      (abs_nonneg _) zero_le_one)
  simpa only [abs_mul, mul_one] using (mul_le_mul_of_nonneg_left hs (abs_nonneg (ci*cj)))

/-- No homothetic or iterated shrinking is imposed; either edge may shrink
arbitrarily faster than the other. The direction variable is a true joint net. -/
theorem actual_classical_limit (ci cj : ℝ) :
    Tendsto (fun r : ℝ × ℝ => regCurv ci cj r.1 r.2)
      (𝓝[{r : ℝ × ℝ | r.1≠0 ∧ r.2≠0}] (0,0)) (𝓝 (ci*cj)) := by
  have h : Continuous (extendedCurv ci cj) := by unfold extendedCurv; fun_prop
  have h' := (h.continuousAt (x:=(0,0))).continuousWithinAt
    (s:={r : ℝ × ℝ | r.1≠0 ∧ r.2≠0})
  apply Tendsto.congr' _ (by simpa [ContinuousWithinAt,extendedCurv] using h')
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (actual_factorization _ _ _ _ hr.1 hr.2).symm

def regLeg (μ c : ℝ) := Real.sin (μ*c)/μ
def branchCenter (μ : ℝ) (n : ℤ) := (n:ℝ)*Real.pi/μ

theorem leg_shift (μ c : ℝ) (n : ℤ) (hμ : μ≠0) :
    regLeg μ (branchCenter μ n+c) = (-1:ℝ)^n * regLeg μ c := by
  have h : μ*(branchCenter μ n+c) = μ*c + n*Real.pi := by
    unfold branchCenter; field_simp; ring
  rw [regLeg,h,Real.sin_add_int_mul_pi,regLeg]; ring

theorem leg_at_center (μ : ℝ) (n : ℤ) (hμ : μ≠0) :
    regLeg μ (branchCenter μ n) = 0 := by simpa [regLeg] using leg_shift μ 0 n hμ

theorem leg_slope_at_center (μ : ℝ) (n : ℤ) (hμ : μ≠0) :
    HasDerivAt (regLeg μ) ((-1:ℝ)^n) (branchCenter μ n) := by
  have h : μ*branchCenter μ n = n*Real.pi := by unfold branchCenter; field_simp
  have d := (((hasDerivAt_id (branchCenter μ n)).const_mul μ).sin).div_const μ
  unfold regLeg
  apply d.congr_deriv
  simp only [id_eq,mul_one,h,Real.cos_int_mul_pi]; field_simp

/-- For n ≠ 0 and fixed nonzero regulator, (sin μc)/μ does NOT approach the
unshifted c at the nπ center. Its local first derivative is instead (-1)^n. -/
theorem unshifted_obstruction (μ : ℝ) (n : ℤ) (hμ : μ≠0) (hn : n≠0) :
    regLeg μ (branchCenter μ n) ≠ branchCenter μ n := by
  rw [leg_at_center μ n hμ,branchCenter]
  exact Ne.symm (div_ne_zero (mul_ne_zero (by exact_mod_cast hn) Real.pi_ne_zero) hμ)

#print axioms actual_classical_limit
#print axioms leg_slope_at_center
#print axioms unshifted_obstruction
end
end LQG.Canonical.Plaquette
