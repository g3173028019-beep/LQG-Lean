import LQG.SpinFoam.BoostWeakEscape
import Mathlib.Algebra.Ring.GeomSum

/-! On the compact-picture sphere use x=cos θ=(1−|z|²)/(1+|z|²).
The boosted principal-series scalar is a simple rational function of x.
A finite polynomial has an *exact* geometric remainder, so velocity windows
admit a certified finite-dimensional approximation even though all boosts do not. -/
namespace LQG.SpinFoam.Boost
open Complex MeasureTheory LightlikePort Filter Finset
open scoped BigOperators Topology
noncomputable section

def sky (z:ℂ):ℝ:=(1-‖z‖^2)/(1+‖z‖^2)
def weight0 (z:ℂ):ℝ:=(1+‖z‖^2)⁻¹
def radialWave (r:ℝ) (z:ℂ):ℝ:=(Real.exp r+Real.exp (-r)*‖z‖^2)⁻¹
def compactCoeff (r:ℝ) (k:ℕ):ℝ:=(-Real.tanh r)^k/(Real.cosh r)
def chartPoly (r:ℝ) (N:ℕ) (z:ℂ):ℝ:=∑ k∈range (N+1),compactCoeff r k*(weight0 z*(sky z)^k)

theorem sky_bound (z:ℂ):|sky z|≤1:=by
  unfold sky;apply abs_le.mpr
  have hp:0<1+‖z‖^2:=by positivity
  constructor
  · apply (le_div_iff₀ hp).mpr;nlinarith [sq_nonneg ‖z‖]
  · apply (div_le_iff₀ hp).mpr;nlinarith [sq_nonneg ‖z‖]

theorem weight_pos (z:ℂ):0<weight0 z:=by unfold weight0;positivity
theorem radial_pos (r:ℝ) (z:ℂ):0<radialWave r z:=by unfold radialWave;positivity

theorem compact_chart (r:ℝ) (z:ℂ) : radialWave r z*(1+Real.tanh r*sky z)=weight0 z/Real.cosh r := by
  have hp:0<1+‖z‖^2:=by positivity
  have hq:0<Real.exp r+Real.exp (-r)*‖z‖^2:=by positivity
  have ht1:=Real.cosh_add_sinh r
  have ht2:=Real.cosh_sub_sinh r
  unfold radialWave weight0 sky
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hp.ne',hq.ne',(Real.cosh_pos r).ne']
  linear_combination ht1+‖z‖^2*ht2

theorem geometric_remainder (r:ℝ) (N:ℕ) (z:ℂ) :
    radialWave r z-chartPoly r N z=radialWave r z*(-Real.tanh r*sky z)^(N+1) := by
  let q:=-Real.tanh r*sky z
  have hc:radialWave r z*(1-q)=weight0 z/Real.cosh r := by simpa [q] using compact_chart r z
  have hp:chartPoly r N z=(weight0 z/Real.cosh r)*(∑ k∈range (N+1),q^k) := by
    rw [chartPoly,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro k _
    simp [compactCoeff,q,mul_pow];ring
  rw [hp,←hc]
  have hgeo:=geom_sum_mul_neg q (N+1)
  change _=radialWave r z*q^(N+1)
  linear_combination -(radialWave r z)*hgeo

theorem geometric_bound (r:ℝ) (N:ℕ) (z:ℂ) :
    |radialWave r z-chartPoly r N z| ≤ |Real.tanh r|^(N+1)*radialWave r z := by
  rw [geometric_remainder,abs_mul,abs_of_pos (radial_pos _ _),abs_pow,abs_mul,abs_neg,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (radial_pos _ _).le
  apply pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  exact mul_le_of_le_one_right (abs_nonneg _) (sky_bound _)

#print axioms geometric_remainder
#print axioms geometric_bound
end
end LQG.SpinFoam.Boost
