import LQG.Phenomenology.QuantumDensitySharpPacket

/-! # Actual Born concentration at any density, with the same remote volume window
The squared Hilbert residual of D is the second central moment of its
measured spectral law. Applying Markov's inequality therefore controls
a real projective density event, including the edges of the band.
No simultaneous projective measurement of noncommuting V and D is used. -/
namespace LQG.Phenomenology.DensityVolume
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityMeasure
open Real Complex Set Filter MeasureTheory
open scoped Topology InnerProductSpace Interval
noncomputable section

def offsetTest (x:ℝ):C(ℝ,ℝ):=ContinuousMap.id ℝ-x • 1

theorem residual_moment (u:Hilb)(hu:‖u‖=1)(x:ℝ):
    (∫t,(t-x)^2 ∂(stateLaw u hu:Measure ℝ))=‖dimensionlessDensity u-(x:ℂ) • u‖^2:=by
  have he:transfer (offsetTest x)=dimensionlessDensity-x • 1:=by
    unfold offsetTest;rw [map_sub,map_smul,map_one,show transfer (ContinuousMap.id ℝ)=dimensionlessDensity from calculus_id]
  let T:=transfer (offsetTest x)
  have hp:inner ℂ (T u) (T u)=inner ℂ u (T (T u)):=trans_symmetric (offsetTest x) _ _
  calc _=∫t:ℝ,(offsetTest x^2) t ∂(stateLaw u hu:Measure ℝ):=by
          apply integral_congr_ae;filter_upwards [] with t;simp [offsetTest]
       _=(inner ℂ u (transfer (offsetTest x^2) u)).re:=state_law u hu _
       _=‖T u‖^2:=by
          rw [map_pow];change (inner ℂ u (T (T u))).re=_;rw [←hp];exact inner_self_eq_norm_sq (𝕜:=ℂ) _
       _=_:=by dsimp only [T];rw [he];rfl

theorem moment_integrable (u:Hilb)(hu:‖u‖=1)(x:ℝ):
    Integrable (fun t:ℝ=>(t-x)^2) (stateLaw u hu:Measure ℝ):=by
  change Integrable _ ((rieszState u).map Subtype.val)
  apply (integrable_map_measure (by fun_prop) measurable_subtypeVal.aemeasurable).mpr
  apply Continuous.integrable_of_hasCompactSupport
  · change Continuous (fun t:SpectralPoints=>((t:ℝ)-x)^2);fun_prop
  · exact HasCompactSupport.of_compactSpace _

theorem box_deviation {z:ℂ}(hz:‖z‖=1){x:ℝ}(he:band z=(x:ℂ)){N:ℕ}(hN:0<N)(L:ℕ){δ:ℝ}(hd:0<δ):
    (stateLaw (boxState N L z) (box_unit hz N L):Measure ℝ).real {t | δ≤|t-x|}≤36/(((L:ℝ)+1)*δ^2):=by
  let u:=boxState N L z
  have h:=mul_meas_ge_le_integral_of_nonneg (μ:=(stateLaw u (box_unit hz N L):Measure ℝ))
      (Eventually.of_forall (fun t:ℝ=>sq_nonneg (t-x))) (moment_integrable u (box_unit hz N L) x) (δ^2)
  rw [residual_moment] at h
  have hset:{t:ℝ | δ^2≤(t-x)^2}={t | δ≤|t-x|}:=by
    ext t;change δ^2≤(t-x)^2 ↔ δ≤|t-x|
    rw [←sq_abs (t-x),sq_le_sq₀ hd.le (abs_nonneg _)]
  rw [hset] at h
  have hb:=box_residual hz hN L;rw [he] at hb
  have hb':‖dimensionlessDensity u-(x:ℂ) • u‖^2≤36/((L:ℝ)+1):=by
    have aux:=pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [mul_pow,scale_square,show (6:ℝ)^2=36 by norm_num] at aux;simpa [div_eq_mul_inv,u] using aux
  change (stateLaw u _:Measure ℝ).real _≤_
  rw [←div_div,le_div_iff₀ (sq_pos_of_pos hd),mul_comm];exact h.trans hb'

theorem sharp_at_any_density {x:ℝ}(hx:x∈Icc (0:ℝ) 1):
    ∃z:ℂ,∃hz:‖z‖=1,∀δ:ℝ,0<δ→
      Tendsto (fun L:ℕ=>(stateLaw (boxState (L^2+1) L z) (box_unit hz _ _):Measure ℝ).real {t | δ≤|t-x|}) atTop (𝓝 0):=by
  obtain ⟨z,hz,hx'⟩:=phase_of_density hx;refine ⟨z,hz,?_⟩;intro δ hδ
  have H:Tendsto (fun L:ℕ=>(36/δ^2)*(1/((L:ℝ)+1))) atTop (𝓝 0):=by
    simpa only [mul_zero] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (36/δ^2))
  refine squeeze_zero (fun _=>measureReal_nonneg) ?_ H
  intro n;exact (box_deviation hz hx' (N:=n^2+1) (by omega) n hδ).trans_eq (by rw [div_mul_eq_div_div];ring)

theorem relative_window_vanishes:Tendsto (fun L:ℕ=>(L:ℝ)/((L:ℝ)^2+3)) atTop (𝓝 0):=by
  apply squeeze_zero' (Eventually.of_forall (fun _=>by positivity)) _ tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h:0<(n:ℝ):=by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) h];nlinarith

end
end LQG.Phenomenology.DensityVolume
#print axioms LQG.Phenomenology.DensityVolume.sharp_at_any_density
#print axioms LQG.Phenomenology.DensityVolume.relative_window_vanishes
