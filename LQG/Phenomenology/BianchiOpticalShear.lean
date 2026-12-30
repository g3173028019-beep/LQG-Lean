import LQG.Phenomenology.BianchiOpticalTail

/-! # The first directional correction to a future light horizon
A time-dependent horizon solves Ṙᵢ=HᵢRᵢ−1. Its bounded solution remembers
integrated differences of expansion; substituting Rᵢ=Hᵢ⁻¹ would produce
the wrong coefficient. An inverse-volume optical clock fixes it. -/
namespace LQG.Phenomenology.AxisOptics
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem inv_deriv {f F:ℝ→ℝ}(df:∀t,HasDerivAt f (F t) t)(t:ℝ):
    HasDerivAt (inverseScale f) (-(F t)*inverseScale f t) t:=by
  convert! (df t).neg.exp using 1;unfold inverseScale;simp only [Pi.neg_apply];ring

theorem radius_deriv {f F:ℝ→ℝ}{H:ℝ}(hH:0<H)(df:∀t,HasDerivAt f (F t) t)(dlim:Tendsto F atTop (𝓝 H))(t:ℝ):
    HasDerivAt (radius f) (F t*radius f t-1) t:=by
  have hc:=continuous_iff_continuousAt.mpr (fun s=>(inv_deriv df s).continuousAt)
  have ht:=tail_derivative hc (inverse_facts hH df dlim).1 t
  convert! (df t).exp.mul ht using 1
  unfold radius inverseScale;simp only [Real.exp_neg]
  field_simp [(Real.exp_pos _).ne'];ring

theorem differential_horizons {f g F G V E:ℝ→ℝ}{H C:ℝ}(hH:0<H)
    (df:∀t,HasDerivAt f (F t) t)(dg:∀t,HasDerivAt g (G t) t)
    (hF:Tendsto F atTop (𝓝 H))(hG:Tendsto G atTop (𝓝 H))
    (Vpos:∀t,0<V t)(vlim:Tendsto V atTop atTop)(dV:∀t,HasDerivAt V (V t*E t) t)
    (hE:Tendsto E atTop (𝓝 (3*H)))(gap:Tendsto (fun t=>V t*(F t-G t)) atTop (𝓝 C)):
    Tendsto (fun t=>V t*(radius f t-radius g t)) atTop (𝓝 (-C/(4*H^2))):=by
  let A:=inverseScale f
  let N:=fun t=>(radius f t-radius g t)*A t
  let D:=fun t=>A t/V t
  have hA:∀t,0<A t:=fun t=>exp_pos _
  have hD:∀t,0<D t:=fun t=>div_pos (hA t) (Vpos t)
  have ha0:Tendsto A atTop (𝓝 0):=(inverse_facts hH df hF).2
  have hf:=metric_horizon hH df hF
  have hg:=metric_horizon hH dg hG
  have hn:Tendsto N atTop (𝓝 0):=by simpa only [sub_self,mul_zero] using (hf.sub hg).mul ha0
  have hd:Tendsto D atTop (𝓝 0):=ha0.div_atTop vlim
  have dn (t:ℝ):HasDerivAt N ((F t-G t)*radius g t*A t) t:=by
    convert! ((radius_deriv hH df hF t).sub (radius_deriv hH dg hG t)).mul (inv_deriv df t) using 1
    simp only [Pi.sub_apply];change (F t-G t)*radius g t*A t=_;dsimp only [A];ring
  have dd (t:ℝ):HasDerivAt D (-(F t+E t)*D t) t:=by
    convert! (inv_deriv df t).div (dV t) (Vpos t).ne' using 1
    dsimp only [D,A];field_simp [(Vpos t).ne'] <;> ring
  have hsum:Tendsto (fun t=>F t+E t) atTop (𝓝 (4*H)):=by convert hF.add hE using 2;ring
  have hsumpos:=hsum.eventually_const_lt (show 0<4*H by positivity)
  have hr:Tendsto (fun t=>((F t-G t)*radius g t*A t)/(-(F t+E t)*D t)) atTop (𝓝 (-C/(4*H^2))):=by
    have hv:=((gap.mul hg).neg).div hsum (by positivity : 4*H≠0)
    rw [show -(C*H⁻¹)/(4*H)= -C/(4*H^2) by ring] at hv
    apply hv.congr';filter_upwards [hsumpos] with t ht
    simp only [Pi.div_apply];dsimp only [D];field_simp [ht.ne',(Vpos t).ne',(hA t).ne'] <;> ring
  have h:=HasDerivAt.lhopital_zero_atTop (Eventually.of_forall dn) (Eventually.of_forall dd)
    (hsumpos.mono (fun t ht=>mul_ne_zero (neg_ne_zero.mpr ht.ne') (hD t).ne')) hn hd hr
  apply h.congr;intro t;dsimp only [N,D]
  field_simp [(Vpos t).ne',(hA t).ne'] <;> ring

end
end LQG.Phenomenology.AxisOptics
#print axioms LQG.Phenomenology.AxisOptics.differential_horizons
