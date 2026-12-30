import LQG.Phenomenology.ThiemannVolumeBandSlope
import LQG.Phenomenology.SolvableSmallVolumeProbability
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Sharp-band transform at the asymptotic GR end
First asymptotic term including *both* sharp spectral edges; the error is
the genuine Riemann–Lebesgue transform of the first derivative. -/
namespace LQG.Phenomenology.ThiemannQuantum
open LQG.Phenomenology MeasureTheory Filter Set Complex
open scoped Topology
noncomputable section

def bandAmp (f:ℝ→ℂ)(t:ℝ):ℂ:=∫k in band,trClock t k*f k
def edgeTerm (f:ℝ→ℂ)(t:ℝ):ℂ:=trClock t 2*f 2-trClock t 1*f 1

theorem rect_decay (f:ℝ→ℂ):
    Tendsto (bandAmp f) atTop (𝓝 0) ∧ Tendsto (bandAmp f) atBot (𝓝 0):=by
  have e:bandAmp f=SolvableProb.linearAmp (band.indicator f):=by
    funext t;unfold bandAmp SolvableProb.linearAmp
    rw [←integral_indicator (s:=band) measurableSet_Ioc]
    apply integral_congr_ae;filter_upwards with k
    by_cases h:k∈band
    · simp only [Set.indicator_of_mem h]
      congr 1;unfold trClock SpectralDomain.branch;push_cast;ring_nf
    · simp [Set.indicator_of_notMem h]
  rw [e];exact SolvableProb.linear_both _

def posSmooth(f:ℝ→ℂ):Prop:=ContDiffOn ℝ 1 f (Ioi 0)
theorem band_sub_pos:Icc (1:ℝ) 2⊆Ioi 0:=fun x h=>lt_of_lt_of_le zero_lt_one h.1
theorem rect_int {f:ℝ→ℂ}(h:ContinuousOn f (Icc 1 2))(t:ℝ):
    IntegrableOn (fun k=>trClock t k*f k) band:=by
  have c:Continuous (trClock t):=by unfold trClock;fun_prop
  exact ((c.continuousOn.mul h).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem sharp_band_ibp {f:ℝ→ℂ}(hf:posSmooth f)(t:ℝ):
    ((t:ℂ)*I)*bandAmp f t=edgeTerm f t-bandAmp (deriv f) t:=by
  have D:=hf.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have F:=hf.continuousOn.mono band_sub_pos
  have DF:=D.mono band_sub_pos
  let e:=trClock t
  let a:ℂ:=(t:ℂ)*I
  have C:Continuous e:=by unfold e trClock;fun_prop
  have hi:IntegrableOn (fun k=>e k*deriv f k) band:=rect_int DF t
  have hj:IntegrableOn (fun k=>a*(e k*f k)) band:=(rect_int F t).const_mul a
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (show (1:ℝ)≤2 by norm_num)
    (C.continuousOn.mul F) (f':=fun k=>e k*deriv f k+a*(e k*f k)) (by
      intro k hk
      have p:k∈Ioi (0:ℝ):=lt_trans zero_lt_one hk.1
      have A:HasDerivAt f (deriv f k) k:=((hf.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds p)).hasDerivAt
      convert (pulse_derivative t k).mul A using 1 <;> dsimp [a,e] <;> ring)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr (hi.add hj))
  rw [intervalIntegral.integral_of_le (by norm_num)] at H
  change (∫ k in band,e k*deriv f k+a*(e k*f k))=_ at H
  rw [integral_add hi hj,integral_const_mul] at H
  unfold bandAmp edgeTerm;dsimp [a,e] at H;linear_combination H

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.sharp_band_ibp
