import LQG.Phenomenology.SolvableClockFrequencyGrid

/-! # Threshold law for arbitrary scalar-frequency insertions, not just the dark state
A positive kᵐ insertion suppresses the physical weight by another m powers
at the threshold. A moving midpoint-grid integral and dominated convergence
control all frequencies. The coefficient uses the true half-line primitive. -/
namespace LQG.Phenomenology.ClockReturn
open Real Complex Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section

def bandPrimitive (m:ℕ)(t:ℝ):ℂ:=-((pole t)⁻¹^(m+3))/((m:ℂ)+3)

theorem bandPrimitive_deriv (m:ℕ)(t:ℝ):HasDerivAt (bandPrimitive m) (bandKernel m t) t:=by
  have hd:HasDerivAt pole 1 t:=((hasDerivAt_id (t:ℂ)).comp_ofReal).sub_const I
  have hz:(m:ℂ)+3≠0:=by exact_mod_cast (show (m:ℕ)+3≠0 by omega)
  convert! (((hd.inv (pole_ne t)).pow (m+3)).neg.div_const ((m:ℂ)+3)) using 1
  unfold bandKernel;simp only [Pi.inv_apply,show m+3-1=m+2 by omega,Nat.cast_add,Nat.cast_ofNat,inv_pow,pow_add]
  field_simp [hz,pole_ne t]

theorem pole_inv_vanishes:Tendsto (fun t:ℝ=>(pole t)⁻¹) atTop (𝓝 0):=by
  have hp:Tendsto (fun t:ℝ=>‖pole t‖) atTop atTop:=
    tendsto_atTop_mono (f:=id) (fun t=>by simpa [pole] using Complex.re_le_norm (pole t)) tendsto_id
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_inv,Function.comp_def] using tendsto_inv_atTop_zero.comp hp

theorem physical_tail_integral (m:ℕ):(∫t in Ici (0:ℝ),bandKernel m t)=I^(m+3)/((m:ℂ)+3):=by
  have hi:Integrable (bandKernel m):=by
    apply integrable_inv_one_add_sq.mono' (continuous_band m).aestronglyMeasurable
    filter_upwards [] with t
    have hn:‖pole t‖^2=1+t^2:=by rw [←Complex.normSq_eq_norm_sq];simp [pole,Complex.normSq_apply];ring
    have hn1:1≤‖pole t‖:=by nlinarith [sq_nonneg t,norm_nonneg (pole t)]
    unfold bandKernel;rw [norm_inv,norm_pow,←hn]
    exact inv_anti₀ (by positivity [lt_of_lt_of_le zero_lt_one hn1]) (pow_le_pow_right₀ hn1 (by omega))
  have h0:Tendsto (bandPrimitive m) atTop (𝓝 0):=by
    change Tendsto (fun t:ℝ=> -((pole t)⁻¹^(m+3))/((m:ℂ)+3)) atTop (𝓝 0)
    simpa only [zero_pow (by omega : m+3≠0),neg_zero,zero_div] using ((pole_inv_vanishes.pow (m+3)).neg.div_const ((m:ℂ)+3))
  have H:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=(0:ℝ)) (fun t _=>bandPrimitive_deriv m t) hi.integrableOn h0
  rw [integral_Ici_eq_integral_Ioi,H];simp [bandPrimitive,pole];ring

theorem midpoint_tends {t:ℝ}(ht:0≤t):Tendsto (fun s:ℝ=>midPoint (spacing s) t) atTop (𝓝 t):=by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have he:Tendsto (fun s:ℝ=>spacing s/2) atTop (𝓝 0):=by
    simpa only [zero_div] using (show Tendsto spacing atTop (𝓝 0) from tendsto_const_nhds.div_atTop tendsto_id).div_const 2
  apply squeeze_zero' (Eventually.of_forall (fun _=>dist_nonneg)) _ he
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  exact midpoint_error (show 0<spacing s by unfold spacing;positivity) ht

theorem momentum_grid_limit (m:ℕ):Tendsto
    (fun s:ℝ=>∑'n:ℕ,((spacing s):ℂ)*bandKernel m (grid (spacing s) n+spacing s/2))
    atTop (𝓝 (I^(m+3)/((m:ℂ)+3))):=by
  let F (s t:ℝ):=bandKernel m (midPoint (spacing s) t)
  have hd:Tendsto (fun s:ℝ=>∫t in Ici (0:ℝ),F s t) atTop (𝓝 (∫t in Ici (0:ℝ),bandKernel m t)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun t:ℝ=>2*(1+t^2)⁻¹)
    · exact Eventually.of_forall (fun s=>((continuous_band m).measurable.comp (midpoint_meas _)).aestronglyMeasurable)
    · filter_upwards [eventually_ge_atTop (2*π)] with s hs
      have h0:0<s:=lt_of_lt_of_le (by positivity : 0<2*π) hs
      have h1:spacing s≤1:=by unfold spacing;apply (div_le_iff₀ h0).mpr;simpa using hs
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact dominated_band (show 0<spacing s by unfold spacing;positivity) h1 ht m
    · exact integrable_inv_one_add_sq.integrableOn.const_mul 2
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact (continuous_band m).continuousAt.tendsto.comp (midpoint_tends ht)
  rw [physical_tail_integral] at hd;apply hd.congr'
  filter_upwards [eventually_ge_atTop (2*π)] with s hs
  have h0:0<s:=lt_of_lt_of_le (by positivity : 0<2*π) hs
  apply Eq.symm;apply grid_integral (by unfold spacing;positivity)
  unfold spacing;apply (div_le_iff₀ h0).mpr;simpa using hs

end
end LQG.Phenomenology.ClockReturn
#print axioms LQG.Phenomenology.ClockReturn.momentum_grid_limit
