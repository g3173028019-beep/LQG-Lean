import LQG.Phenomenology.RotatingHorizonCentralWindow

/-! # Mesoscopic angular momentum and the intermediate logarithmic entropy
For 2m area punctures, J=s~z√m, the dimension is asymptotically
4^m m^(-1)·2z exp(−z²)/√π, if the finite level cannot clip a
physical return path. Thus a third regime has coefficient −1·log m,
between fixed-J and extensive-J limits. -/
namespace LQG.Phenomenology.Horizon.Rotation
open LQG.Phenomenology.Horizon
open Real Filter
open scoped Topology
noncomputable section

theorem meso_prelim {s:ℕ→ℕ}{z:ℝ}(H:Tendsto (fun m:ℕ=>(s m:ℝ)/sqrt m) atTop (𝓝 z)):
    Tendsto (fun m:ℕ=>(s m:ℝ)/m) atTop (𝓝 0) ∧
    (∀ᶠm in atTop,2*s m≤m) ∧ Tendsto (fun m:ℕ=>4*(s m:ℝ)^3/(m:ℝ)^2) atTop (𝓝 0):=by
  have hr:Tendsto (fun m:ℕ=>1/sqrt (m:ℝ)) atTop (𝓝 0):=(tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 1
  have ht:Tendsto (fun m:ℕ=>(s m:ℝ)/m) atTop (𝓝 0):=by
    have h:=H.mul hr;rw [mul_zero] at h;apply h.congr';filter_upwards [] with m
    change (s m:ℝ)/sqrt m*(1/sqrt m)=(s m:ℝ)/m
    rw [div_mul_div_comm,mul_one,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  refine ⟨ht,?_,?_⟩
  · filter_upwards [ht.eventually_lt_const (by norm_num:0<(1/2:ℝ)),eventually_gt_atTop (0:ℕ)] with m hm hm'
    have hn:0<(m:ℝ):=by exact_mod_cast hm'
    have h:= (div_lt_iff₀ hn).mp hm
    exact_mod_cast (show (2:ℝ)*s m≤m by linarith)
  · have h:=(((H.pow 3).mul hr).const_mul 4);rw [mul_zero,mul_zero] at h
    apply h.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    have hsqrt:0<sqrt (m:ℝ):=by positivity
    change 4*(((s m:ℝ)/sqrt m)^3*(1/sqrt m))=_
    have hg:sqrt (m:ℝ)^4=(m:ℝ)^2:=by rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [div_pow,div_mul_div_comm,mul_one,←pow_succ,hg];ring

theorem gaussian_bias {s:ℕ→ℕ}{z:ℝ}(H:Tendsto (fun m:ℕ=>(s m:ℝ)/sqrt m) atTop (𝓝 z)):
    Tendsto (fun m:ℕ=>binBias m (s m)) atTop (𝓝 (exp (-(z^2)))):=by
  have P:=meso_prelim H
  have hz:Tendsto (fun m:ℕ=>residual m (s m)) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) P.2.2
      (Eventually.of_forall (fun _=>abs_nonneg _)) (P.2.1.mono (fun m h=>bias_error m (s m) h))
  have hh:=(Real.continuous_exp.tendsto _).comp (hz.sub (H.pow 2));rw [zero_sub] at hh
  apply hh.congr';filter_upwards [] with m
  change exp (residual m (s m)-((s m:ℝ)/sqrt m)^2)=_
  rw [residual,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),add_sub_cancel_right,exp_log (bin_bias_pos _ _)]

theorem meso_count {k:ℕ→ℕ}{s:ℕ→ℕ}{z:ℝ}(H:Tendsto (fun m:ℕ=>(s m:ℝ)/sqrt m) atTop (𝓝 z))
    (hw:∀ᶠm in atTop,m+s m≤k m):
    Tendsto (fun m:ℕ=>(states (k m) (2*m) (2*s m):ℝ)*m/4^m) atTop (𝓝 (2*z*exp (-(z^2))/sqrt π)):=by
  have P:=meso_prelim H
  have hn:Tendsto (fun m:ℕ=>1/(m:ℝ)) atTop (𝓝 0):=tendsto_one_div_atTop_nhds_zero_nat
  have hr:Tendsto (fun m:ℕ=>1/sqrt (m:ℝ)) atTop (𝓝 0):=(tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 1
  have hd:=((P.1.const_add 1).add hn).inv₀ (by norm_num : (1:ℝ)+0+0≠0)
  have hlim:=((normalized_central_limit.mul (gaussian_bias H)).mul ((H.const_mul 2).add hr)).mul hd
  simp only [add_zero,inv_one,mul_one] at hlim
  rw [show 1/sqrt π*exp (-(z^2))*(2*z)=2*z*exp (-(z^2))/sqrt π by ring] at hlim
  apply hlim.congr';filter_upwards [hw,P.2.1,eventually_gt_atTop (0:ℕ)] with m hK hs hm
  have hsn:s m≤m:=by omega
  have he:=finite_level_count (m:=m-s m) (j:=2*s m) (by omega:1≤k m) (by omega)
  rw [show 2*(m-s m)+2*s m=2*m by omega,Nat.cast_sub hsn] at he
  change normalizedCentral m*binBias m (s m)*(2*((s m:ℝ)/sqrt m)+1/sqrt m)*(1+(s m:ℝ)/m+1/m)⁻¹=_
  unfold normalizedCentral binBias;rw [he];push_cast
  have hc:(m.centralBinom:ℝ)≠0:=by exact_mod_cast (Nat.centralBinom_pos m).ne'
  field_simp [hc,show (m:ℝ)≠0 by positivity,show sqrt (m:ℝ)≠0 by positivity,show (m:ℝ)-(s m:ℝ)+2*s m+1≠0 by linarith [show 0≤(s m:ℝ) by positivity,show 0≤(m:ℝ) by positivity]] <;> ring

end
end LQG.Phenomenology.Horizon.Rotation
#print axioms LQG.Phenomenology.Horizon.Rotation.meso_count
