import LQG.Phenomenology.SolvableClockExactQuadrature
import LQG.Phenomenology.SolvableClockMoments
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Distinct Klein–Gordon weighting of the same physical spectral modes
In the dimensionless clock and momentum convention, the two real
responses are ∫w(k)cos(sk)/k dk (symmetric) and ∫w(k)sin(sk)/k dk
(sine propagator). A single relativistic positive-frequency branch has
another factor 1/2. Neither response is a Born probability.
Calcagni–Gielen–Oriti arXiv:1011.4290 Eqs. (22)–(30). -/
namespace LQG.Phenomenology.ClockReturn.Quadrature
open Real Complex Filter Set MeasureTheory
open LQG.Phenomenology.SpectralDomain LQG.Phenomenology.SolvableProb
open scoped Topology
noncomputable section

def kgWeight (k:ℝ):ℝ:=firstWeight k/k
def kgChannel (s k:ℝ):ℂ:=branch s k*(kgWeight k:ℂ)
def differentiated (s k:ℝ):ℂ:=I*((firstWeight k:ℂ)*branch s k)
def kgResponse (s:ℝ):ℂ:=∫k in Ioi (0:ℝ),kgChannel s k

theorem weight_pos {k:ℝ}(hk:0<k):0<firstWeight k:=by
  unfold firstWeight;positivity [Real.sinh_pos_iff.mpr (mul_pos pi_pos hk)]

theorem weight_int:IntegrableOn firstWeight (Ioi (0:ℝ)):=by
  have hi:=(inserted_integrable 0 0).norm
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  simp only [inserted,pow_zero,one_mul,ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (weight_pos hk)]

theorem kg_weight_int:IntegrableOn kgWeight (Ioi (0:ℝ)):=by
  have meas:Measurable kgWeight:=by unfold kgWeight firstWeight;fun_prop
  rw [←Ioc_union_Ioi_eq_Ioi (a:=(0:ℝ)) (b:=1) zero_le_one,integrableOn_union]
  constructor
  · apply (integrableOn_const (C:=8/π) (s:=Ioc (0:ℝ) 1) (by simp)).mono' meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
    have h:=Real.self_le_sinh_iff.mpr (mul_nonneg pi_pos.le hk.1.le)
    have hs:=Real.sinh_pos_iff.mpr (mul_pos pi_pos hk.1)
    rw [kgWeight,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (weight_pos hk.1).le hk.1.le)]
    unfold firstWeight
    rw [div_le_iff₀ hk.1,div_le_iff₀ hs]
    calc 8*k^3 ≤ 8*k^2 :=by nlinarith [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hk.2)]
         _ = 8/π*k*(π*k) :=by field_simp [pi_ne_zero]
         _ ≤ _ :=mul_le_mul_of_nonneg_left h (mul_nonneg (by positivity) hk.1.le)
  · apply (weight_int.mono_set (Ioi_subset_Ioi zero_le_one)).mono' meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hh:1<k:=hk;have hp:=weight_pos (zero_lt_one.trans hh)
    rw [kgWeight,Real.norm_eq_abs,abs_of_pos (div_pos hp (zero_lt_one.trans hh))]
    exact div_le_self hp.le hh.le

theorem kg_channel_int (s:ℝ):IntegrableOn (kgChannel s) (Ioi (0:ℝ)):=by
  apply kg_weight_int.norm.mono' (by unfold kgChannel kgWeight firstWeight branch;fun_prop)
  apply Eventually.of_forall;intro k
  simp only [kgChannel,norm_mul,unit_branch,one_mul,Complex.norm_real];rfl

theorem kg_differentiated {k:ℝ}(hk:0<k)(s:ℝ):HasDerivAt (fun u=>kgChannel u k) (differentiated s k) s:=by
  have he:=((((hasDerivAt_id (s:ℂ)).const_mul I).mul_const (k:ℂ)).cexp.comp_ofReal).mul_const (kgWeight k:ℂ)
  apply he.congr_deriv
  unfold differentiated branch kgWeight;simp only [id_eq];push_cast
  field_simp [show (k:ℂ)≠0 by exact_mod_cast hk.ne']

theorem kg_derivative (s:ℝ):HasDerivAt kgResponse (I*clockAmp s) s:=by
  have h:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=kgChannel) (F':=differentiated)
    (μ:=volume.restrict (Ioi (0:ℝ))) (bound:=firstWeight) (s:=univ) (x₀:=s) (by simp)
    (Eventually.of_forall fun t=>(kg_channel_int t).aestronglyMeasurable) (kg_channel_int s)
    (by unfold differentiated firstWeight branch;fun_prop) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      intro t _;simp [differentiated,unit_branch,abs_of_pos (weight_pos hk)])
    weight_int (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      exact fun t _=>kg_differentiated hk t)
  apply h.2.congr_deriv
  rw [clock_integral,←integral_const_mul];rfl

end
end LQG.Phenomenology.ClockReturn.Quadrature
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.kg_derivative
