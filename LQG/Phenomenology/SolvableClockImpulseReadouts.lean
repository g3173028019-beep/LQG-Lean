import LQG.Phenomenology.SolvableClockAllImpulse

/-! # All-volume cosine readout and normalized impulse packet
For any fixed positive or negative time the sine response sourced at
the first volume has a normalizable, explicitly measured distribution.
Normalization is of the *filtered* packet sin(s√Θ/κ)/(√Θ/κ)|1⟩.
It must not be assigned to the unitary positive-frequency state. -/
namespace LQG.Phenomenology.ClockReturn.Quadrature
open LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.DensityWeyl LQG.Phenomenology.DensityVolume
open Real Complex Filter Set Finset
noncomputable section

theorem cosine_all_volumes (n:ℕ)(s:ℝ):(transition 0 n s).re=
    siteWeight n*(1-(rapid s)^2)*(rapid s)^(2*n)*((2*(n:ℝ)+1)-(2*(n:ℝ)+3)*(rapid s)^2):=by
  have f:(schKernel (statePoly n) s).re=(transition 0 n s).re:=by
    rw [connect_wave];unfold transition detector;simp [show statePoly 0=1 by rfl]
  have d:=(sine_deriv (statePoly n) s).deriv
  change deriv (responseSite n) s=(schKernel (statePoly n) s).re at d
  have h:=(((power_deriv (2*n+1) s).sub (power_deriv (2*n+3) s)).const_mul (2*siteWeight n)).deriv
  rw [impulse_all_volumes] at d;rw [←f,←d];change deriv (profile n) s=_
  rw [show deriv (profile n) s=_ from h];unfold powSlope drag
  rw [show 2*n+1-1=2*n by omega,show 2*n+3-1=2*n+2 by omega,pow_add];push_cast;ring

theorem response_sq (n:ℕ)(s:ℝ):(responseSite n s)^2=
    (4*rapid s^2*(1-rapid s^2)^2)*(((n:ℝ)+1)*(rapid s^4)^n):=by
  rw [impulse_all_volumes];unfold profile
  have h:rapid s^(2*n+1)-rapid s^(2*n+3)=(1-rapid s^2)*(rapid s^(2*n)*rapid s):=by ring
  rw [h,mul_pow,mul_pow,real_weight_square];ring

def packetNormSq (s:ℝ):ℝ:=∑'n:ℕ,(responseSite n s)^2
def detectorProb (s:ℝ)(n:ℕ):ℝ:=(responseSite n s)^2/packetNormSq s

theorem spiral_range (s:ℝ):‖rapid s^4‖<1:=by
  rw [norm_pow,Real.norm_eq_abs,rapid_tanh];exact pow_lt_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one _) (by decide)

theorem geometric_packet {r:ℝ}(hr:‖r‖<1):
    HasSum (fun n:ℕ=>((n:ℝ)+1)*r^n) (1/(1-r)^2):=by
  have h:1-r≠0:=sub_ne_zero.mpr fun h=>by simp [←h] at hr
  have hh:=(hasSum_coe_mul_geometric_of_norm_lt_one hr).add (hasSum_geometric_of_norm_lt_one hr)
  rw [show r/(1-r)^2+(1-r)⁻¹=1/(1-r)^2 by field_simp [h];ring] at hh
  exact hh.congr_fun fun n=>by ring

theorem packet_norm (s:ℝ):packetNormSq s=4*rapid s^2/(1+rapid s^2)^2:=by
  let y:=rapid s;have hr:=spiral_range s
  have h1:0<1-y^2:=by
    have hy:|y|<1:=by rw [show y=Real.tanh (s/2) from rapid_tanh s];exact Real.abs_tanh_lt_one _
    rcases abs_lt.mp hy with ⟨a,b⟩;nlinarith [mul_pos (show 0<1-y by linarith) (show 0<1+y by linarith)]
  have h2:1+y^2≠0:=by positivity
  unfold packetNormSq;simp_rw [response_sq,tsum_mul_left,(geometric_packet hr).tsum_eq]
  change 4*y^2*(1-y^2)^2*(1/(1-y^4)^2)=4*y^2/(1+y^2)^2
  rw [show 1-y^4=(1-y^2)*(1+y^2) by ring];field_simp [h1.ne',h2] <;> ring

theorem negative_binomial {s:ℝ}(hs:s≠0)(n:ℕ):detectorProb s n=
    ((n:ℝ)+1)*(1-rapid s^4)^2*(rapid s^4)^n:=by
  let y:=rapid s
  have hq:Real.exp (-s)≠1:=by intro h;exact hs (neg_eq_zero.mp (Real.exp_injective (h.trans Real.exp_zero.symm)))
  have hy:y≠0:=div_ne_zero (sub_ne_zero.mpr hq.symm) (by positivity)
  unfold detectorProb;rw [response_sq,packet_norm]
  change (4*y^2*(1-y^2)^2*((n+1:ℝ)*(y^4)^n))/(4*y^2/(1+y^2)^2)=((n:ℝ)+1)*(1-y^4)^2*(y^4)^n
  rw [div_div_eq_mul_div];field_simp [hy];ring

end
end LQG.Phenomenology.ClockReturn.Quadrature
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.cosine_all_volumes
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.negative_binomial
