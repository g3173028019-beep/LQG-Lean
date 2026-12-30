import LQG.Phenomenology.VanishingVolumeClock
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Directional metric ratios and their first decaying coefficient
If θ=V'/V tends to a nonzero expansion rate and V times a Hubble
difference has a finite limit, derive both a finite positive metric
ratio and its fractional residual V(r/r∞−1). Ratios of physical
lengths retain a choice of fiducial scales, but this fractional
residual does not depend on a constant rescaling of r.
-/
namespace LQG.Phenomenology.VolumeClock
open Real Filter
open scoped Topology
noncomputable section

theorem expanding_shape {V E L D:ℝ→ℝ} {θ C:ℝ} (hθ:0<θ)
    (hV:∀t,0<V t) (hv:∀t,HasDerivAt V (V t*E t) t) (hd:∀t,HasDerivAt L (D t) t)
    (hVt:Tendsto V atTop atTop) (hE:Tendsto E atTop (𝓝 θ))
    (hQ:Tendsto (fun t=>V t*D t) atTop (𝓝 C)) :
    ∃r:ℝ,0<r ∧ Tendsto (fun t=>exp (L t)) atTop (𝓝 r) ∧
      Tendsto (fun t=>V t*(exp (L t)/r-1)) atTop (𝓝 (-C/θ)):=by
  let Y:=fun t=>1/V t;let G:=fun t=> -(E t)/V t
  have hY:Tendsto Y atTop (𝓝 0):=hVt.const_div_atTop 1
  have hg (t):HasDerivAt Y (G t) t:=by
    apply (((hasDerivAt_const t (1:ℝ)).div (hv t) (hV t).ne')).congr_deriv
    dsimp only [G];field_simp [(hV t).ne'];ring
  have hN : ∀ᶠ t in atTop, G t≠0:=(hE.eventually_const_lt hθ).mono
    (fun t ht=>div_ne_zero (neg_ne_zero.mpr ht.ne') (hV t).ne')
  have hR : Tendsto (fun t=>D t/G t) atTop (𝓝 (-C/θ)):=by
    apply (hQ.neg.div hE hθ.ne').congr'
    filter_upwards [hE.eventually_const_lt hθ] with t ht
    change -(V t*D t)/E t=D t/(-(E t)/V t)
    field_simp [(hV t).ne',ht.ne']
  obtain ⟨l,hL,_⟩:=tail_asymptote hd hg hY hN hR
  let r:=exp l;let F:=fun t=>exp (L t)/r-1
  let F':=fun t=>exp (L t)/r*D t
  have hr:0<r:=exp_pos _
  have hExp : Tendsto (fun t=>exp (L t)) atTop (𝓝 r):=(continuous_exp.tendsto l).comp hL
  have hU : Tendsto (fun t=>exp (L t)/r) atTop (𝓝 1):=by simpa [hr.ne'] using hExp.div_const r
  have hF:Tendsto F atTop (𝓝 0):=by simpa only [sub_self] using hU.sub_const 1
  have hf (t) : HasDerivAt F (F' t) t:=by
    apply ((((hd t).exp).div_const r).sub_const 1).congr_deriv
    change exp (L t)*D t/r=exp (L t)/r*D t;ring
  have hR' : Tendsto (fun t=>F' t/G t) atTop (𝓝 (-C/θ)):=by
    have ha:=hU.mul hR
    rw [one_mul] at ha
    exact ha.congr (fun t=>by change (exp (L t)/r)*(D t/G t)=exp (L t)/r*D t/G t;ring)
  have HH:=HasDerivAt.lhopital_zero_atTop (Eventually.of_forall hf) (Eventually.of_forall hg) hN hF hY hR'
  exact ⟨r,hr,hExp,HH.congr (fun t=>by dsimp [F,Y];rw [div_div_eq_mul_div,div_one,mul_comm])⟩

end
end LQG.Phenomenology.VolumeClock

#print axioms LQG.Phenomenology.VolumeClock.expanding_shape
