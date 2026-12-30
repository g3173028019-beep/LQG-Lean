import LQG.Phenomenology.SolvableClockSymmetricPoles

/-! # Real quadrature evaluated in closed form for all scalar times
Although the full positive-frequency return decays by a power, its real
part, equivalently its even-in-time cosine response, decays exponentially.
This is an amplitude (signed), not a Born probability. -/
namespace LQG.Phenomenology.ClockReturn.Quadrature
open Real Complex Filter Finset
open scoped Topology ComplexConjugate
noncomputable section

def realProfile (q:ℝ):ℝ:= -8*q*(1-4*q+q^2)/(1+q)^4

theorem cubic_geometric {r:ℂ}(hr:‖r‖<1):
    ∑'n:ℕ,(n:ℂ)^3*r^n=r*(1+4*r+r^2)/(1-r)^4:=by
  rw [tsum_pow_mul_geometric_of_norm_lt_one 3 hr]
  have h:1-r≠0:=sub_ne_zero.mpr fun hh=>by simp [←hh] at hr
  norm_num [sum_range_succ,Nat.stirlingSecond,Nat.factorial]
  field_simp [h];ring

theorem reflected (s:ℝ):clockAmp (-s)=conj (clockAmp s):=by
  have hh (n:ℕ):kernelTerm (-s) n=conj (kernelTerm s n):=by
    unfold kernelTerm frequency
    simp only [map_div₀,map_one,map_pow,map_sub,map_mul,Complex.conj_I,Complex.conj_ofReal,ofReal_neg]
    ring
  calc
    clockAmp (-s)=96*∑'n:ℕ,kernelTerm (-s) n:=clock_series _
    _=96*∑'n:ℕ,conj (kernelTerm s n):=congrArg (fun a:ℂ=>96*a) (tsum_congr hh)
    _=conj (96*∑'n:ℕ,kernelTerm s n):=by rw [map_mul,Complex.conj_tsum,map_ofNat]
    _=conj (clockAmp s):=congrArg _ (clock_series s).symm

theorem exact_past_future (s:ℝ):(clockAmp s).re=realProfile (Real.exp (-s)):=by
  have pos {t:ℝ}(ht:0<t):(clockAmp t).re=realProfile (Real.exp (-t)):=by
    let q:=Real.exp (-t)
    have hq:‖(-(q:ℂ))‖<1:=by
      rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)];exact Real.exp_lt_one_iff.mpr (by linarith)
    have h:=real_q_series ht
    rw [cubic_geometric hq] at h
    apply Complex.ofReal_injective
    change ((clockAmp t).re:ℂ)=((realProfile q:ℝ):ℂ)
    rw [h];unfold realProfile;push_cast;ring
  rcases lt_trichotomy s 0 with h|h|h
  · have hh:=(pos (neg_pos.mpr h));rw [reflected,Complex.conj_re,neg_neg] at hh
    rw [hh,Real.exp_neg,realProfile,realProfile];field_simp [(Real.exp_pos s).ne',(show 1+Real.exp s≠0 by positivity)];ring
  · subst s;norm_num [zero_time,realProfile]
  · exact pos h

theorem real_exponential_tail:Tendsto (fun s:ℝ=>Real.exp s*(clockAmp s).re) atTop (𝓝 (-8)):=by
  let F:=fun q:ℝ=> -8*(1-4*q+q^2)/(1+q)^4
  have h:Tendsto (fun s:ℝ=>F (Real.exp (-s))) atTop (𝓝 (F 0)):=
    (show ContinuousAt F 0 by unfold F;fun_prop (disch:=norm_num)).tendsto.comp (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have he(t:ℝ):Real.exp t*Real.exp (-t)=1:=by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  simpa only [show F 0= -8 by norm_num [F]] using h.congr (fun t=>by
    rw [exact_past_future];unfold F realProfile;linear_combination (8*(1-4*Real.exp (-t)+(Real.exp (-t))^2)/(1+Real.exp (-t))^4)*(he t))

end
end LQG.Phenomenology.ClockReturn.Quadrature
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.exact_past_future
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.real_exponential_tail
