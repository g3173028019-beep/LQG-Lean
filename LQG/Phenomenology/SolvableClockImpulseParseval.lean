import LQG.Phenomenology.SolvableClockConstructed
import LQG.Phenomenology.SolvableClockOneSidedGenerator

/-! # Parseval saturation for an independently prepared continuum spectral probe
The wave packet sin(sk)/k belongs to the true folded spectral space. Its
spectral norm is independently calculated from the normalized first spectral
measure before any completeness of the orthogonal volume modes is assumed.
It agrees with the sum of squared lattice response amplitudes. -/
namespace LQG.Phenomenology.ClockReturn.Spectral
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.ClockReturn.Dirichlet LQG.Phenomenology.ClockReturn.Poisson LQG.Phenomenology.DensityWeyl
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def sineProbe (s k:ℝ):ℝ:=sin (s*k)/k
def probeLine (s k:ℝ):ℝ:=firstWeight k*(sineProbe s k)^2
def probeVelocity (s k:ℝ):ℝ:=kgWeight k*sin ((2*s)*k)
def spectralMass (s:ℝ):ℝ:=∫k in Ioi (0:ℝ),probeLine s k

theorem probe_bound (s k:ℝ):|sineProbe s k|≤|s|:=by
  by_cases hk:k=0
  · simp [sineProbe,hk]
  · have H:|sin (s*k)|≤|s*k|:=Real.abs_sin_le_abs
    rw [sineProbe,abs_div,div_le_iff₀ (abs_pos.mpr hk)];simpa only [abs_mul] using H

theorem probe_line_int(s:ℝ):IntegrableOn (probeLine s) (Ioi 0):=by
  apply (weight_int.const_mul (|s|^2)).mono' (by unfold probeLine sineProbe firstWeight;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  change ‖firstWeight k*(sineProbe s k)^2‖≤|s|^2*firstWeight k
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_pos hk).le (sq_nonneg _)),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (weight_pos hk).le
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (probe_bound s k) 2

theorem probe_deriv (s:ℝ){k:ℝ}(hk:0<k):HasDerivAt (fun t=>probeLine t k) (probeVelocity s k) s:=by
  have D:=(((((hasDerivAt_id s).mul_const k).sin.div_const k).pow 2).const_mul (firstWeight k))
  apply D.congr_deriv
  unfold probeVelocity kgWeight;norm_num [id_eq] <;> try rw [mul_assoc 2 s k,sin_two_mul]
  field_simp [hk.ne'] <;> ring

theorem spectral_mass_d (s:ℝ):HasDerivAt spectralMass (responseSite 0 (2*s)) s:=by
  have D:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=probeLine) (F':=probeVelocity)
    (μ:=volume.restrict (Ioi (0:ℝ))) (bound:=kgWeight) (s:=univ) (x₀:=s) (by simp)
    (Eventually.of_forall fun t=>(probe_line_int t).aestronglyMeasurable) (probe_line_int s)
    (by unfold probeVelocity kgWeight firstWeight;fun_prop)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk;intro t _
        have hp:0<kgWeight k:=div_pos (weight_pos hk) hk
        rw [probeVelocity,Real.norm_eq_abs,abs_mul,abs_of_pos hp]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_sin_le_one ((2*t)*k)) hp.le)
    kg_weight_int (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk;exact fun t _=>probe_deriv t hk)
  apply D.2.congr_deriv
  rw [responseSite,sine_filtered];apply setIntegral_congr_fun measurableSet_Ioi;intro k _
  simp only [probeVelocity,kgWeight,filteredSin,spectralSin,show statePoly 0=1 from rfl,Polynomial.eval_one,one_mul];ring

theorem independent_mass (s:ℝ):spectralMass s=(rapid (2*s))^2:=by
  have g(t:ℝ):HasDerivAt (fun u=>rapid (2*u)^2) (responseSite 0 (2*t)) t:=by
    apply (((rapid_deriv (2*t)).comp t ((hasDerivAt_id t).const_mul 2)).pow 2).congr_deriv
    rw [impulse_all_volumes];simp [profile,siteWeight,drag];ring
  have H:=eq_of_fderiv_eq (𝕜:=ℝ) (f:=spectralMass) (g:=fun u=>rapid (2*u)^2)
    (fun t=>(spectral_mass_d t).differentiableAt) (fun t=>(g t).differentiableAt) (fun t=>by rw [(spectral_mass_d t).hasFDerivAt.fderiv,(g t).hasFDerivAt.fderiv]) 0 (by simp [spectralMass,probeLine,sineProbe,rapid])
  exact congrFun H s

theorem rapid_double(s:ℝ):rapid (2*s)=2*rapid s/(1+rapid s^2):=by
  let q:=exp (-s)
  have h:exp (-(2*s))=q^2:=by unfold q;rw [sq,←exp_add];congr 1;ring
  unfold rapid;rw [h];change (1-q^2)/(1+q^2)=2*((1-q)/(1+q))/(1+((1-q)/(1+q))^2)
  have hq:0<q:=exp_pos _
  field_simp [show 1+q≠0 by positivity,show 1+q^2≠0 by positivity,show (1+q)^2+(1-q)^2≠0 by positivity];ring

theorem impulse_parseval(s:ℝ):packetNormSq s=spectralMass s:=by rw [packet_norm,independent_mass,rapid_double,div_pow,mul_pow];norm_num

end
end LQG.Phenomenology.ClockReturn.Spectral
#print axioms LQG.Phenomenology.ClockReturn.Spectral.impulse_parseval
