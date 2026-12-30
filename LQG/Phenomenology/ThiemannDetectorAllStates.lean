import LQG.Phenomenology.ThiemannDetectorSpectralRow
import LQG.Phenomenology.SolvableSmallVolumeProbability

/-! # Every dk-normalizable state has a bounded finite-volume detector
Physical spectral amplitudes are multiplied by the square-integrable row
built from the normalized two-region holonomy modes. No compact support,
smoothness, energy or volume moment is required of the input state. -/
namespace LQG.Phenomenology.ThiemannQuantum
open LQG.Phenomenology LQG.Phenomenology.FlatFLRW Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

theorem two_caps_mem {f:ℝ→ℝ}(F:Measurable f){A B:ℝ}
    (h:∀k:ℝ,0<k→|f k|≤A ∧ k*|f k|≤B):MemLp f 2 momMeasure:=by
  apply (memLp_two_iff_integrable_sq_norm F.aestronglyMeasurable).2
  change IntegrableOn (fun k=>‖f k‖^2) (Ioi 0)
  rw [←Ioc_union_Ioi_eq_Ioi (a:=0) (b:=1) zero_le_one,integrableOn_union]
  have m:Measurable (fun k=>‖f k‖^2):=F.norm.pow_const 2
  constructor
  · have c:IntegrableOn (fun _:ℝ=>A^2) (Ioc (0:ℝ) 1):=continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    apply c.mono' m.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with k hk
    rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h k hk.1).1 2
  · have c:=((integrableOn_Ioi_rpow_of_lt (show (-(2:ℝ))< -1 by norm_num) zero_lt_one).const_mul (B^2))
    apply c.mono' m.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with k hk
    have p:0<k:=lt_trans zero_lt_one hk
    have z:|f k|≤B/k:=(le_div_iff₀ p).mpr (by simpa only [mul_comm] using (h k p).2)
    rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs,Real.rpow_neg p.le,Real.rpow_two,←div_eq_mul_inv,←div_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) z 2

theorem row_mem (M:Model)(b N:ℝ):MemLp (spatialRow M b N) 2 momMeasure:=
  two_caps_mem (row_measurable M b N) (fun _ hk=>full_row_cap M b N hk)

def rowNorm(n:ℕ):ℝ:=4*Real.sqrt (TRFourier.harmonic n)/Real.pi
def physicalRow(M:Model)(b:ℝ)(n:ℕ)(k:ℝ):ℂ:=(rowNorm n:ℂ)*(spatialRow M b (TRFourier.harmonic n) k:ℂ)
def siteClock(M:Model)(b:ℝ)(f:ℝ→ℂ)(n:ℕ)(s:ℝ):ℂ:=
  ∫k in Ioi (0:ℝ),trClock s k*(f k*physicalRow M b n k)

theorem pair_int (M:Model)(b:ℝ){f:ℝ→ℂ}(hf:MemLp f 2 momMeasure)(n:ℕ):
    IntegrableOn (fun k=>f k*physicalRow M b n k) (Ioi 0):=by
  have R:MemLp (physicalRow M b n) 2 momMeasure:=((row_mem M b (TRFourier.harmonic n)).ofReal).const_mul (rowNorm n:ℂ)
  exact hf.integrable_mul R

theorem all_state_volume_detector (M:Model)(b:ℝ){f:ℝ→ℂ}(hf:MemLp f 2 momMeasure)(n:ℕ):
    IntegrableOn (fun k=>f k*physicalRow M b n k) (Ioi 0) ∧
    Tendsto (siteClock M b f n) atTop (𝓝 0) ∧ Tendsto (siteClock M b f n) atBot (𝓝 0):=by
  refine ⟨pair_int M b hf n,?_⟩
  let g:=fun k=>f k*physicalRow M b n k
  have e:siteClock M b f n=SolvableProb.linearAmp ((Ioi (0:ℝ)).indicator g):=by
    funext s;unfold siteClock SolvableProb.linearAmp
    rw [←integral_indicator (s:=Ioi (0:ℝ)) measurableSet_Ioi]
    apply integral_congr_ae;filter_upwards with k
    by_cases h:k∈Ioi (0:ℝ)
    · simp only [Set.indicator_of_mem h];congr 1;unfold trClock SpectralDomain.branch;push_cast;ring_nf
    · simp [Set.indicator_of_notMem h]
  rw [e];exact SolvableProb.linear_both _

theorem all_state_fixed_windows (M:Model)(b:ℝ){f:ℝ→ℂ}(hf:MemLp f 2 momMeasure)(D:Finset ℕ):
    Tendsto (fun s:ℝ=>∑n∈D,‖siteClock M b f n s‖^2) atTop (𝓝 0) ∧
    Tendsto (fun s:ℝ=>∑n∈D,‖siteClock M b f n s‖^2) atBot (𝓝 0):=by
  constructor
  · simpa using tendsto_finsetSum D (fun n _=>((all_state_volume_detector M b hf n).2.1.norm).pow 2)
  · simpa using tendsto_finsetSum D (fun n _=>((all_state_volume_detector M b hf n).2.2.norm).pow 2)

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.all_state_fixed_windows
