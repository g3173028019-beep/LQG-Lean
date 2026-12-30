import LQG.Phenomenology.SolvableClockWeightedTail

/-! # Spectral threshold orders of the actual sLQC propagator
If a coherent volume preparation cancels the order-k⁰ bra ratio to the
minimal volume, the next k² term has a genuinely different clock tail.
Here all orders are covered at once, with their relative complex phases. -/
namespace LQG.Phenomenology.ClockReturn
open Real Complex Filter
open scoped Topology BigOperators
noncomputable section

theorem frequency_factor {s:ℝ}(hs:0<s)(n:ℕ):frequency n s=(s:ℂ)*pole (grid (spacing s) n+spacing s/2):=by
  unfold frequency ladder pole grid spacing;push_cast
  field_simp [show (s:ℂ)≠0 by exact_mod_cast hs.ne']

theorem moment_scaling {s:ℝ}(hs:0<s)(m:ℕ):(s:ℂ)^(m+3)*momentAmp m s=
    (8*((m+3).factorial:ℂ)/(π:ℂ))*(∑'n:ℕ,((spacing s):ℂ)*bandKernel m (grid (spacing s) n+spacing s/2)):=by
  have h0:(s:ℂ)≠0:=by exact_mod_cast hs.ne'
  have hu (n:ℕ):(spacing s:ℂ)*bandKernel m (grid (spacing s) n+spacing s/2)=
      ((spacing s:ℂ)*(s:ℂ)^(m+4))*momentPole m s n:=by
    unfold momentPole bandKernel;rw [frequency_factor hs,mul_pow,mul_inv];field_simp [h0,pole_ne]
  simp_rw [hu,tsum_mul_left,moment_expansion]
  unfold spacing;push_cast;rw [show m+4=m+3+1 by omega,pow_succ (s:ℂ)]
  field_simp [h0,show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero];ring

theorem moment_tail (m:ℕ):Tendsto (fun s:ℝ=>(s:ℂ)^(m+3)*momentAmp m s) atTop
    (𝓝 (8*((m+2).factorial:ℂ)*I^(m+3)/(π:ℂ))):=by
  have h:=(momentum_grid_limit m).const_mul (8*((m+3).factorial:ℂ)/(π:ℂ))
  have c:(8*((m+3).factorial:ℂ)/(π:ℂ))*(I^(m+3)/((m:ℂ)+3))=8*((m+2).factorial:ℂ)*I^(m+3)/(π:ℂ):=by
    rw [show (m+3).factorial=(m+3)*(m+2).factorial from Nat.factorial_succ (m+2),Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    field_simp [show (m:ℂ)+3≠0 by exact_mod_cast (show m+3≠0 by omega),show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero]
  rw [c] at h
  apply h.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs;exact (moment_scaling hs m).symm

theorem second_moment_tail:Tendsto (fun s:ℝ=>(s:ℂ)^5*momentAmp 2 s) atTop (𝓝 (192*I/(π:ℂ))):=by
  simpa [pow_succ,Complex.I_mul_I,Nat.factorial, show (8:ℂ)*24=192 by norm_num] using moment_tail 2

theorem second_moment_subleading:Tendsto (fun s:ℝ=>(s:ℂ)^3*momentAmp 2 s) atTop (𝓝 0):=by
  have h0:Tendsto (fun s:ℝ=>(s:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (show Tendsto (fun x:ℝ=>x⁻¹) atTop (𝓝 0) from tendsto_inv_atTop_zero)
  have h:=(h0.pow 2).mul second_moment_tail
  simp only [zero_pow two_ne_zero,zero_mul] at h
  apply h.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  simp only [inv_pow];field_simp [show (s:ℂ)≠0 by exact_mod_cast hs.ne']

end
end LQG.Phenomenology.ClockReturn
#print axioms LQG.Phenomenology.ClockReturn.moment_tail
#print axioms LQG.Phenomenology.ClockReturn.second_moment_tail
