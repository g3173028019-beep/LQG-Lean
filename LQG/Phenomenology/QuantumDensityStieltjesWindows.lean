import LQG.Phenomenology.QuantumDensityThresholdMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Inverting the measured sLQC response on a finite density interval
This is a direct Stieltjes inversion proof, not an appeal to an assumed
absolutely continuous spectral ansatz. Integrating the exact Poisson
kernel first in the measured energy gives a difference of arctangents;
its bounded limit is π times the interval indicator. -/
namespace LQG.Phenomenology.DensityInversion
open LQG.Phenomenology.DensityMeasure LQG.Phenomenology.DensityWeyl
open Complex Real Filter Set MeasureTheory
open scoped Topology ENNReal Interval
noncomputable section

def height (n:ℕ):ℝ:=1/((n:ℝ)+1)
def absorptive (n:ℕ)(x:ℝ):ℝ:= -(siteResponse ((x:ℂ)+height n*I)).im
def poisson (η x s:ℝ):ℝ:=η/((x-s)^2+η^2)
def stepVal (n:ℕ)(a b s:ℝ):ℝ:=arctan ((b-s)*((n:ℝ)+1))-arctan ((a-s)*((n:ℝ)+1))

theorem height_pos (n:ℕ):0<height n:=by unfold height;positivity
theorem poisson_bound {η:ℝ}(hη:0<η)(x s:ℝ):|poisson η x s|≤1/η:=by
  unfold poisson;rw [abs_of_nonneg (by positivity)]
  apply (div_le_div_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hη)) hη).mpr
  nlinarith [sq_nonneg (x-s)]

theorem poisson_integral (a b s:ℝ)(n:ℕ):
    (∫x in a..b,poisson (height n) x s)=stepVal n a b s:=by
  let η:=height n
  have hη:0<η:=height_pos n
  have he:∀x:ℝ,(x-s)^2+η^2≠0:=fun _=>(add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hη)).ne'
  have hh (x:ℝ):HasDerivAt (fun x:ℝ=>arctan ((x-s)/η)) (poisson η x s) x:=by
    have h:= (hasDerivAt_arctan ((x-s)/η)).comp x (((hasDerivAt_id x).sub_const s).div_const η)
    convert h using 1 <;> try rfl
    unfold poisson;field_simp [hη,he x];ring
  have hc:Continuous (fun x:ℝ=>poisson η x s):=continuous_const.div₀ (by fun_prop) he
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hh x) (hc.intervalIntegrable (a:=a) (b:=b))
  convert h using 1;unfold stepVal η height;simp [div_eq_mul_inv]

theorem spectral_swap (a b:ℝ)(hab:a≤b)(n:ℕ):
    (∫x in a..b,absorptive n x)=∫s:SpectralPoints,stepVal n a b s ∂measure:=by
  let η:=height n
  let ν:Measure ℝ:=volume.restrict (Ioc a b)
  let f:=fun x:ℝ=>fun s:SpectralPoints=>poisson η x s
  haveI :IsFiniteMeasure ν:=Real.isFiniteMeasure_restrict_Ioc _ _
  have hη:0<η:=height_pos n
  have fcont:Continuous (Function.uncurry f):=by
    apply continuous_const.div₀ (by fun_prop)
    intro p;exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hη)).ne'
  have hI:Integrable (Function.uncurry f) (ν.prod measure):=by
    apply (integrable_const (1/η:ℝ)).mono' fcont.aestronglyMeasurable
    exact Eventually.of_forall (fun p=>poisson_bound hη p.1 p.2)
  rw [intervalIntegral.integral_of_le hab]
  calc
    (∫x,absorptive n x ∂ν)=∫x,∫s,f x s ∂measure ∂ν:=integral_congr_ae (Eventually.of_forall (fun x=>poisson_law x η hη))
    _=∫s,∫x,f x s ∂ν ∂measure:=integral_integral_swap hI
    _=_:=integral_congr_ae (Eventually.of_forall (fun s=>by change (∫x in Ioc a b,poisson η x s)=_;rw [←intervalIntegral.integral_of_le hab];exact poisson_integral a b s n))

theorem site_ne_ae (a:ℝ):∀ᵐs:SpectralPoints ∂measure,(s:ℝ)≠a:=by
  have h:=full_band_ac (show (volume:Measure ℝ) {a}=0 from measure_singleton a)
  rw [ae_iff];unfold densityLaw at h;rw [Measure.map_apply measurable_subtypeVal (measurableSet_singleton a)] at h
  simpa only [not_not,Set.preimage,Set.mem_singleton_iff] using h

theorem arctan_step {t:ℝ}(ht:t≠0):
    Tendsto (fun n:ℕ=>arctan (t*((n:ℝ)+1))) atTop (𝓝 (if 0<t then π/2 else -(π/2))):=by
  have h:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=(tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  rcases lt_or_gt_of_ne ht with h'|h'
  · rw [if_neg h'.not_gt];apply tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds |>.comp;exact (tendsto_const_mul_atBot_of_neg h').mpr h
  · rw [if_pos h'];exact (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ((tendsto_const_mul_atTop_of_pos h').mpr h)

def spectralWindow (a b:ℝ):Set SpectralPoints:=(fun s:SpectralPoints=>(s:ℝ)) ⁻¹' Ioo a b

theorem step_indicator (a b:ℝ)(hab:a<b):
    ∀ᵐs:SpectralPoints ∂measure,Tendsto (fun n=>stepVal n a b s) atTop (𝓝 ((spectralWindow a b).indicator (fun _=>π) s)):=by
  filter_upwards [site_ne_ae a,site_ne_ae b] with s ha hb
  have h:=(arctan_step (sub_ne_zero.mpr hb.symm)).sub (arctan_step (sub_ne_zero.mpr ha.symm))
  rcases lt_or_gt_of_ne ha with h'|h'
  · have hh:=h'.trans hab;rw [if_pos (sub_pos.mpr hh),if_pos (sub_pos.mpr h'),sub_self] at h
    rw [Set.indicator_of_notMem (show s∉spectralWindow a b from fun p=>p.1.not_gt h')];exact h
  · rcases lt_or_gt_of_ne hb with h''|h''
    · rw [if_pos (sub_pos.mpr h''),if_neg (not_lt.mpr (sub_nonpos.mpr h'.le)),show π/2- -(π/2)=π by ring] at h
      rw [Set.indicator_of_mem (show s∈spectralWindow a b from ⟨h',h''⟩)];exact h
    · rw [if_neg (not_lt.mpr (sub_nonpos.mpr h''.le)),if_neg (not_lt.mpr (sub_nonpos.mpr h'.le)),sub_self] at h
      rw [Set.indicator_of_notMem (show s∉spectralWindow a b from fun p=>p.2.not_gt h'')];exact h

theorem mass_from_resolvent (a b:ℝ)(hab:a<b):
    Tendsto (fun n=>∫x in a..b,absorptive n x) atTop (𝓝 (π*densityLaw.real (Ioo a b))):=by
  let S:=spectralWindow a b
  have hm:MeasurableSet S:=measurable_subtypeVal measurableSet_Ioo
  have h:=tendsto_integral_of_dominated_convergence (μ:=measure) (fun _:SpectralPoints=>π)
    (F:=fun n s=>stepVal n a b s) (f:=S.indicator (fun _=>π))
    (fun n=>by have hc:Continuous (fun s:SpectralPoints=>stepVal n a b s):=by unfold stepVal;fun_prop
               exact hc.aestronglyMeasurable)
    (integrable_const _) (fun n=>Eventually.of_forall (fun s=>by
      rw [Real.norm_eq_abs,abs_le];unfold stepVal
      constructor <;> linarith [arctan_lt_pi_div_two ((b-(s:ℝ))*((n:ℝ)+1)),arctan_lt_pi_div_two ((a-(s:ℝ))*((n:ℝ)+1)),
        neg_pi_div_two_lt_arctan ((b-(s:ℝ))*((n:ℝ)+1)),neg_pi_div_two_lt_arctan ((a-(s:ℝ))*((n:ℝ)+1))]))
    (step_indicator a b hab)
  rw [integral_indicator hm,setIntegral_const] at h
  have ht:densityLaw.real (Ioo a b)=measure.real S:=by unfold densityLaw Measure.real;rw [Measure.map_apply measurable_subtypeVal measurableSet_Ioo];rfl
  rw [ht,mul_comm];simp only [smul_eq_mul] at h
  exact h.congr' (Eventually.of_forall (fun n=>(spectral_swap a b hab.le n).symm))

end
end LQG.Phenomenology.DensityInversion
#print axioms LQG.Phenomenology.DensityInversion.mass_from_resolvent
