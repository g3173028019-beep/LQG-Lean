import LQG.Phenomenology.ThiemannDetectorResidence

/-! # A small-volume detector and a scattering interferometer differ
Even when the reduced scattering contrast stays macroscopic as its support
collapses to k=0, the probability on every *fixed* finite set of actual
volume labels tends to zero uniformly in scalar clock and extension.
Working with an actual norm-bounded incoming state is essential. -/
namespace LQG.Phenomenology.ThiemannQuantum
open Real Set MeasureTheory Filter LQG.Phenomenology.FlatFLRW
noncomputable section

private theorem band_L1 {K:ℝ}(P:0<K){f:ℝ→ℂ}(F:MemLp f 2 momMeasure)
    (unit:(∫k,‖f k‖^2 ∂momMeasure)≤1):
    (∫k in Ioc 0 K,‖f k‖)≤√K:=by
  let ν:Measure ℝ:=volume.restrict (Ioc (0:ℝ) K)
  have m:ν≤momMeasure:=Measure.restrict_mono (fun _ z=>z.1) le_rfl
  letI : IsFiniteMeasure ν:=⟨by simp [ν,Real.volume_Ioc]⟩
  have mask:ν.real univ=K:=by simp [ν,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal P.le]
  have one:MemLp (fun _:ℝ=>(1:ℂ)) (ENNReal.ofReal (2:ℝ)) ν:=memLp_const _
  have F':MemLp f (ENNReal.ofReal (2:ℝ)) ν:=by simpa using F.mono_measure m
  have Z:=integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two F' one
  have H:(∫k,‖f k‖ ∂ν)≤√(∫k,‖f k‖^2 ∂ν)*√K:=by
    simpa only [norm_one,mul_one,Real.rpow_two,one_pow,integral_const,smul_eq_mul,
      mask,←Real.sqrt_eq_rpow] using Z
  have J:(∫k,‖f k‖^2 ∂ν)≤1:=(integral_mono_measure m
    (Eventually.of_forall fun k=>sq_nonneg ‖f k‖)
    ((memLp_two_iff_integrable_sq_norm F.aestronglyMeasurable).1 F)).trans unit
  exact H.trans (by simpa using mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt J) (Real.sqrt_nonneg K))

theorem actual_lowpass_site (M:Model)(β s:ℝ)(n:ℕ){K:ℝ}(P:0<K)
    {f:ℝ→ℂ}(F:MemLp f 2 momMeasure)(unit:(∫k,‖f k‖^2 ∂momMeasure)≤1)
    (support:∀ᵐ k ∂momMeasure,K<k→f k=0):
    ‖siteClock M β f n s‖≤siteCap M false n*√K:=by
  let B:=Ioc (0:ℝ) K
  let ν:Measure ℝ:=volume.restrict B
  let V:=fun k=>trClock s k*(f k*physicalRow M β n k)
  have sb:B⊆Ioi 0:=fun _ z=>z.1
  have m:ν≤momMeasure:=Measure.restrict_mono sb le_rfl
  letI : IsFiniteMeasure ν:=⟨by simp [ν,B,Real.volume_Ioc]⟩
  have repr:siteClock M β f n s=∫k,V k ∂ν:=by
    calc _=∫k,B.indicator V k ∂momMeasure:=by
            apply integral_congr_ae
            filter_upwards [support,ae_restrict_mem (μ:=volume) measurableSet_Ioi] with k h hk
            by_cases m:k∈B
            · simp [V,m]
            · have y:K<k:=lt_of_not_ge (fun h'=>m ⟨hk,h'⟩)
              simp [V,m,h y]
         _=_:=by
          rw [integral_indicator measurableSet_Ioc]
          change (∫k,V k ∂(volume.restrict (Ioi (0:ℝ))).restrict B)=_
          rw [Measure.restrict_restrict_of_subset sb]
  have G:Integrable (fun k=>f k*physicalRow M β n k) ν:=(pair_int M β F n).mono_measure m
  have A:Integrable (fun k=>‖V k‖) ν:=by
    apply G.norm.congr
    filter_upwards with k;simp [V,norm_mul,trClock_unit]
  have C:0≤siteCap M false n:=by unfold siteCap;positivity
  have L:Integrable (fun k=>‖f k‖) ν:=((F.mono_measure m).integrable (by norm_num)).norm
  have bound:(∫k,‖V k‖ ∂ν)≤∫k,siteCap M false n*‖f k‖ ∂ν:=by
    apply integral_mono_ae A (L.const_mul _)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with k hk
    change k∈Ioc (0:ℝ) K at hk
    simp only [V,norm_mul,trClock_unit,one_mul]
    rw [mul_comm];exact mul_le_mul_of_nonneg_right (measured_row_caps M β n hk.1).1 (norm_nonneg _)
  rw [repr]
  exact (norm_integral_le_integral_norm V).trans (bound.trans (by rw [integral_const_mul];
    exact mul_le_mul_of_nonneg_left (band_L1 P F unit) C))

theorem actual_lowpass_window (M:Model)(β s:ℝ)(D:Finset ℕ){K:ℝ}(P:0<K)
    {f:ℝ→ℂ}(F:MemLp f 2 momMeasure)(unit:(∫k,‖f k‖^2 ∂momMeasure)≤1)
    (support:∀ᵐ k ∂momMeasure,K<k→f k=0):
    (∑n∈D,‖siteClock M β f n s‖^2)≤K*∑n∈D,(siteCap M false n)^2:=by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum;intro n _
  have v:=pow_le_pow_left₀ (norm_nonneg _) (actual_lowpass_site M β s n P F unit support) 2
  simpa only [mul_pow,Real.sq_sqrt P.le,mul_comm K] using v

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.actual_lowpass_window
