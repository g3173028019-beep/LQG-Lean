import LQG.Continuum.HanSignedProbabilityLoss
import LQG.Continuum.HanPhysicalTimeSpectrum
/-! Physical second spectral moment of the same *one-step* transfer
matrix: at fixed spatial volume the actual two-period partition has every
subunit exponential lower rate on the matched area-parity branch. -/
noncomputable section
open Matrix Complex Finset MeasureTheory Filter
open scoped Topology ENNReal
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar Pocket CenterResidue
variable {S:Type*}[Fintype S][AddCommGroup S]
theorem uniform_absolute_ceiling {V:Type*}[Fintype V][AddCommGroup V]{t:ℝ}(ht:t∈band)
 (δ:Axis→V)(g:ℝ){m:ℕ}(hm:1 ≤ m):
 (absMass δ t g m).toReal≤(capCost V).toReal:=by
  apply ENNReal.toReal_mono capCost_lt.ne
  exact lintegral_mono (oriented_absolute_bound δ (by omega:3≤3*m+1) (band_switch ht).1 g)
theorem pair_moment (D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ)(F:Features (seam D A l g false)):
 (∑i,(transfer_hermitian D ha p g F).eigenvalues i^2)=∫Z,(fullModel (directions D (1:ZMod 2)) A l g Z).re ∂siteMeasure (S×ZMod 2):=by
  have z:partitionAt D A l g 2 (by decide)=((∑i,(transfer_hermitian D ha p g F).eigenvalues i^2:ℝ):ℂ):=
    (thermal_trace D ha p g F 1).trans (hermitian_power_trace (transfer_hermitian D ha p g F) 2)
  have e:=congrArg Complex.re z
  rw [Complex.ofReal_re] at e;rw [←e];exact (integral_re (full_L1 (directions D (1:ZMod 2)) ha p g)).symm
theorem pair_signed_floor (D:Fin 3→S){t:ℝ}(ht:t∈band)(nt:CenterResidue.eta t≠0)(g:ℝ){s:ℝ}(sp:0<s)(s1:s<1):
 ∃L:ℝ,0<L ∧ ∀ᶠm:ℕ in atTop,∀hm:1 ≤ m,aligned t m→∀F:Features (seam D (3*m+1) (t^3/4) g false),
 L*s^m≤∑i,(transfer_hermitian D (by omega:3≤3*m+1) (band_switch ht).1 g F).eigenvalues i^2:=by
  let δ:=directions D (1:ZMod 2)
  obtain ⟨C,cp,Z⟩:=vacuum_subexponential ht δ g sp s1
  obtain ⟨B,r,_,r0,r1,Sg⟩:=aligned_exponential_sign ht nt δ g
  have q:Tendsto (fun m:ℕ=>B*r^m) atTop (𝓝 0):=by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).const_mul B
  refine ⟨C/2,by positivity,?_⟩
  filter_upwards [q.eventually_lt_const (by norm_num:(0:ℝ)<1/2),Sg] with m near sign
  intro hm al F
  have A:=ENNReal.toReal_mono (mass_finite ht δ g hm).ne (Z m hm)
  rw [ENNReal.toReal_ofReal (mul_nonneg cp.le (pow_nonneg sp.le _))] at A
  have p:0<(absMass δ t g m).toReal:=absMass_real_pos ht δ g hm
  have d:1/2≤ meanSign δ t g m:=by linarith only [(sign al).2,near]
  have zz:= (le_div_iff₀ p).mp d
  rw [pair_moment D (by omega:3≤3*m+1) (band_switch ht).1 g F]
  change _≤∫Z,(fullModel δ (3*m+1) (t^3/4) g Z).re ∂siteMeasure (S×ZMod 2)
  linarith only [A,zz]
#print axioms uniform_absolute_ceiling
#print axioms pair_signed_floor
end LQG.Continuum.HanReflect
