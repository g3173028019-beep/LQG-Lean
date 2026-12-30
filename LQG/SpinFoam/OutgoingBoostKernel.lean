import LQG.SpinFoam.BoostMomentReduction

/-! For fixed nonzero spin, the large-rapidity (infrared) problem is
not the fixed-rapidity high-spin limit. A single complex power on the
complete positive half-line gives its exact outgoing edge coefficient. -/
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Set Filter Laplace
open scoped Topology ComplexConjugate
noncomputable section

/-- At the forward endpoint, time convention as in the native boost integral. -/
def outgoingPower (γ:ℝ)(n:ℕ):ℂ:= -1-(n:ℂ)/2*(1+γ*I)

theorem outgoing_re (γ:ℝ)(n:ℕ):(outgoingPower γ n).re= -1-(n:ℝ)/2:=by simp [outgoingPower,Complex.mul_re,Complex.div_ofNat_re]

theorem split_powers (γ:ℝ)(n:ℕ){a t:ℝ}(ha:0 ≤ a)(ht:0 ≤ t):
  reduced a γ n t=(((1+t:ℝ):ℂ)^outgoingPower γ n)*(((1+a*t:ℝ):ℂ)^conj (outgoingPower γ n)):=by
  let X:=1+t;let Y:=1+a*t
  have hx:0<X:=by dsimp [X];positivity
  have hy:0<Y:=by dsimp [Y];positivity
  have A:((amp a t:ℝ):ℂ)=Complex.exp (-(↑(Real.log X)+↑(Real.log Y))):=by
    rw [Complex.exp_neg,Complex.exp_add,←ofReal_exp,←ofReal_exp,Real.exp_log hx,Real.exp_log hy]
    simp only [amp,ofReal_inv,ofReal_mul];rfl
  change Complex.exp ((n:ℂ)*phase a γ t)*(amp a t:ℂ)=((X:ℂ)^outgoingPower γ n)*((Y:ℂ)^conj (outgoingPower γ n))
  rw [A,cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne'),
    ←ofReal_log hx.le,←ofReal_log hy.le,←Complex.exp_add,←Complex.exp_add]
  congr 1
  simp only [X,Y,phase,outgoingPower,map_sub,map_neg,map_one,map_mul,map_add,map_div₀,map_ofNat,map_natCast,
    conj_ofReal,conj_I,ofReal_div,ofReal_add,ofReal_neg,ofReal_ofNat,ofReal_mul,ofReal_sub]
  ring

theorem shift_integrable {s:ℝ}(hs:s < -1):IntegrableOn (fun t:ℝ=>(1+t)^s) (Ioi 0):=by
  have e:(fun x:ℝ=>1+x)⁻¹' Ioi 1=Ioi 0:=by ext x;simp
  have H:=((measurePreserving_add_left volume (1:ℝ)).integrableOn_comp_preimage (measurableEmbedding_addLeft _) (f:=fun t:ℝ=>t^s) (s:=Ioi 1)).mpr (integrableOn_Ioi_rpow_of_lt hs zero_lt_one)
  rwa [e] at H

theorem outgoing_integral (γ:ℝ){n:ℕ}(hn:0<n):
    (∫t in Ioi (0:ℝ),reduced 0 γ n t)= -1/(outgoingPower γ n+1):=by
  have e:(fun x:ℝ=>1+x)⁻¹' Ioi 1=Ioi 0:=by ext x;simp
  have hs:(outgoingPower γ n).re < -1:=by rw [outgoing_re];exact sub_lt_self _ (by positivity)
  have H:=(measurePreserving_add_left volume (1:ℝ)).setIntegral_preimage_emb (measurableEmbedding_addLeft _) (fun x:ℝ=>(x:ℂ)^outgoingPower γ n) (Ioi 1)
  rw [e,integral_Ioi_cpow_of_lt hs zero_lt_one,ofReal_one,one_cpow] at H
  rw [←H];apply setIntegral_congr_fun measurableSet_Ioi;intro t ht
  simp [split_powers γ n (a:=0) le_rfl (le_of_lt ht)]

theorem reduced_rapidity_limit (γ:ℝ){n:ℕ}(hn:0<n):
    Tendsto (fun R:ℝ=>∫t in Ioi (0:ℝ),reduced (radialParam R) γ n t) atTop
        (𝓝 (-1/(outgoingPower γ n+1))):=by
  let b(t:ℝ):=(1+t)^(outgoingPower γ n).re
  have hs:(outgoingPower γ n).re < -1:=by rw [outgoing_re];exact sub_lt_self _ (by positivity)
  have hm(R:ℝ):Measurable (reduced (radialParam R) γ n):=by unfold reduced amp phase;fun_prop
  have hb(R:ℝ):∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),‖reduced (radialParam R) γ n t‖ ≤ b t:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have a:0 ≤ radialParam R:=(Real.exp_pos _).le
    have X:0 < 1+t:=by linarith [mem_Ioi.mp ht]
    have Y:(1:ℝ) ≤ 1+radialParam R*t:=le_add_of_nonneg_right (mul_nonneg a (le_of_lt ht))
    rw [split_powers γ n a (le_of_lt ht),norm_mul,norm_cpow_eq_rpow_re_of_pos X,norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le Y),conj_re]
    exact mul_le_of_le_one_right (Real.rpow_nonneg X.le _) (Real.rpow_le_one_of_one_le_of_nonpos Y (by linarith))
  have hR:Tendsto radialParam atTop (𝓝 0):=by
    exact (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ)<0)))
  have lim:∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),Tendsto (fun R:ℝ=>reduced (radialParam R) γ n t) atTop (𝓝 (reduced 0 γ n t)):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have hx:(1:ℝ)+t≠0:=ne_of_gt (by linarith [mem_Ioi.mp ht])
    have h:ContinuousAt (fun a:ℝ=>reduced a γ n t) 0:=by unfold reduced phase amp;fun_prop (disch:=simp [hx])
    exact h.tendsto.comp hR
  simpa only [outgoing_integral γ hn] using tendsto_integral_filter_of_dominated_convergence b (Eventually.of_forall fun R=>(hm R).aestronglyMeasurable) (Eventually.of_forall hb) (shift_integrable hs) lim
#print axioms split_powers
#print axioms outgoing_integral
#print axioms reduced_rapidity_limit
end
end LQG.SpinFoam.Magnetic
