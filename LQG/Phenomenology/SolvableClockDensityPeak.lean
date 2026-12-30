import LQG.Phenomenology.SolvableClockStrongTime
import LQG.Phenomenology.QuantumDensityMomentumLimit
import Mathlib.Topology.Order.Compact

/-! # What replaces the ill-defined universal bounce of the volume expectation
Every nonzero normalized positive-frequency state has a continuous
strictly positive history of *measured matter density*. It tends to
zero in both time directions and attains a strictly subcritical global
maximum at a finite scalar time. The complete above-threshold episode
is compact; no uniqueness, universality of its height, or Friedmann
trajectory is asserted. -/
namespace LQG.Phenomenology.ClockReturn.Dilution
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityVolume
open Complex Real Metric Filter Set
open scoped Topology InnerProductSpace
noncomputable section

def clockDensity (V:PhysicalClock)(f:Hilb)(s:ℝ):ℝ:=densityMean (V.evolve s f)

theorem continuous_density (V:PhysicalClock)(f:Hilb):Continuous (clockDensity V f):=by
  unfold clockDensity densityMean;apply Complex.continuous_re.comp
  exact (physical_strong_continuity V f).inner (dimensionlessDensity.continuous.comp (physical_strong_continuity V f))

theorem strict_clock_density (V:PhysicalClock)(f:Hilb)(hf:‖f‖=1)(s:ℝ):
    0<clockDensity V f s ∧ clockDensity V f s<1:=by
  have hn:‖V.evolve s f‖=1:=((V.evolve s).norm_map f).trans hf
  have hz:V.evolve s f≠0:=by intro h;rw [h,norm_zero] at hn;norm_num at hn
  simpa only [hn,one_pow,clockDensity,densityMean] using strict_density _ hz

theorem density_at_infinity (V:PhysicalClock)(f:Hilb)(hf:‖f‖=1):
    Tendsto (clockDensity V f) (cocompact ℝ) (𝓝 0):=by
  rw [cocompact_eq_atBot_atTop]
  have bh:=both_density_limits V f
  have hd: Tendsto (fun s=>dimensionlessDensity (V.evolve s f)) (atBot⊔atTop) (𝓝 0):=bh.2.sup bh.1
  apply squeeze_zero (fun s=>(strict_clock_density V f hf s).1.le) _ (tendsto_zero_iff_norm_tendsto_zero.mp hd)
  intro s
  exact (re_inner_le_norm (𝕜:=ℂ) (V.evolve s f) (dimensionlessDensity (V.evolve s f))).trans_eq
    (by rw [(V.evolve s).norm_map,hf,one_mul])

theorem finite_subcritical_peak (V:PhysicalClock)(f:Hilb)(hf:‖f‖=1):
    ∃s₀:ℝ,0<clockDensity V f s₀ ∧ clockDensity V f s₀<1 ∧ ∀s,clockDensity V f s≤clockDensity V f s₀:=by
  obtain ⟨s,H⟩:=(continuous_density V f).exists_forall_ge' 0
    ((density_at_infinity V f hf).eventually_le_const (strict_clock_density V f hf 0).1)
  exact ⟨s,(strict_clock_density V f hf s).1,(strict_clock_density V f hf s).2,H⟩

theorem compact_density_episode (V:PhysicalClock)(f:Hilb)(hf:‖f‖=1){δ:ℝ}(hd:0<δ):
    IsCompact {s:ℝ|δ≤clockDensity V f s}:=by
  obtain ⟨K,hK,hnot⟩:=hasBasis_cocompact.eventually_iff.mp ((density_at_infinity V f hf).eventually_lt_const hd)
  apply hK.of_isClosed_subset (isClosed_le continuous_const (continuous_density V f))
  intro s hs;by_contra h;exact not_lt_of_ge hs (hnot h)

end
end LQG.Phenomenology.ClockReturn.Dilution
#print axioms LQG.Phenomenology.ClockReturn.Dilution.finite_subcritical_peak
#print axioms LQG.Phenomenology.ClockReturn.Dilution.compact_density_episode
