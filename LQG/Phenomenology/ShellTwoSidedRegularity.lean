import LQG.Phenomenology.ShellOrientedBranches
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # When the published throat coefficient is recovered
For a *two-sided* nonnegative extrinsic-curvature root and surface
density differentiable in proper time, the root vanishes to first order
at the bounce. The Friedmann equation then forces either a degenerate
turn or the coefficient printed in (29). This supplies the missing
boundary hypothesis and reconciles the one-sided counterexample. -/
namespace LQG.Phenomenology.ShellJunction
open Filter Set Real
open scoped Topology
noncomputable section

theorem origin_slope {f:ℝ→ℝ} {a:ℝ} (hf:HasDerivAt f a 0) (h0:f 0=0):
    Tendsto (fun t:ℝ=>f t/t) (𝓝[≠] 0) (𝓝 a):=by
  simpa [h0,div_eq_mul_inv,mul_comm] using hf.tendsto_slope_zero

theorem second_jet {X U:ℝ→ℝ}{R a:ℝ}(hX:X 0=R)(hU:U 0=0)
    (hD:∀ᶠ t in 𝓝 0,HasDerivAt X (U t) t) (hA:HasDerivAt U a 0):
    Tendsto (fun t:ℝ=>(X t-R)/t^2) (𝓝[≠] 0) (𝓝 (a/2)):=by
  have hD0:=mem_of_mem_nhds hD
  have hnum: Tendsto (fun t:ℝ=>X t-R) (𝓝[≠] 0) (𝓝 0):=by
    simpa only [hX,sub_self] using (hD0.continuousAt.tendsto.sub_const R).mono_left nhdsWithin_le_nhds
  have hden:Tendsto (fun t:ℝ=>t^2) (𝓝[≠] 0) (𝓝 0):=by
    simpa only [id_eq,zero_pow (by decide : 2≠0)] using ((tendsto_id (x:=(𝓝 (0:ℝ)))).pow 2).mono_left nhdsWithin_le_nhds
  apply HasDerivAt.lhopital_zero_nhdsNE (f':=U) (g':=fun t=>2*t) _ _ _ hnum hden
  · apply ((origin_slope hA hU).div_const 2).congr;intro t;ring
  · filter_upwards [hD.filter_mono nhdsWithin_le_nhds] with t ht;simpa using ht.sub_const R
  · filter_upwards with t;simpa using (hasDerivAt_id t).fun_pow 2
  · filter_upwards [self_mem_nhdsWithin] with t ht;exact mul_ne_zero (by norm_num) ht

theorem regular_bounce_dichotomy (M R a:ℝ) (hR:0<R) (X U S:ℝ→ℝ) (hX:X 0=R) (hU:U 0=0)
    (hS:S 0= -(4*π*R)⁻¹) (hSD:DifferentiableAt ℝ S 0)
    (hD:∀ᶠ t in 𝓝 0,HasDerivAt X (U t) t) (hA:HasDerivAt U a 0)
    (hJ:∀ᶠ t in 𝓝 0,positiveRoot M R (X t) (U t) (S t)):
    a=0 ∨ a/R=(M-R)/(2*R^3):=by
  let A:ℝ→ℝ:=fun t=>shellAlpha (X t) (S t)
  have hz:A 0=0:=by dsimp [A,shellAlpha];rw [hX,hS];field_simp [hR.ne',Real.pi_ne_zero];norm_num
  have hmin:IsLocalMin A 0:=by
    change ∀ᶠ t in 𝓝 0,A 0≤A t
    rw [hz];filter_upwards [hJ] with t ht;exact ((oriented_friedmann_iff ..).mp ht).1
  have hD0:HasDerivAt X (U 0) 0:=mem_of_mem_nhds hD
  have hAd:DifferentiableAt ℝ A 0:=by
    have hXd:=hD0.differentiableAt
    dsimp [A,shellAlpha];fun_prop
  have hA0:HasDerivAt A 0 0:=by have hh:=hAd.hasDerivAt;rw [hmin.deriv_eq_zero] at hh;exact hh
  have hXt:Tendsto X (𝓝[≠] 0) (𝓝 R):=by simpa only [hX] using (hD0.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ)))
  have hl: Tendsto (fun t:ℝ=>lapse M (X t)) (𝓝[≠] 0) (𝓝 (1-M/R)):=
    tendsto_const_nhds.sub (tendsto_const_nhds.div hXt hR.ne')
  have hr:=(second_jet hX hU hD hA).div hXt hR.ne'
  have hRHS:=((origin_slope hA0 hz).pow 2).sub (hl.mul hr)
  have hLHS:=(origin_slope hA hU).pow 2
  have hsame:Tendsto (fun t:ℝ=>(U t/t)^2) (𝓝[≠] 0) (𝓝 (0^2-(1-M/R)*(a/2/R))):=by
    apply hRHS.congr'
    filter_upwards [hJ.filter_mono nhdsWithin_le_nhds,hXt.eventually (lt_mem_nhds hR),self_mem_nhdsWithin] with t ht hx ht0
    have hw:=((oriented_friedmann_iff ..).mp ht).2
    change 0<X t at hx;change t≠0 at ht0
    change (A t/t)^2-lapse M (X t)*((X t-R)/t^2/X t)=(U t/t)^2
    rw [div_pow,div_pow,hw];dsimp [A,radialFactor];field_simp [hx.ne',ht0]
  have ha:=tendsto_nhds_unique hLHS hsame
  have hp:a*(a*2*R^2-(M-R))=0:=by field_simp [hR.ne'] at ha;linear_combination ha
  rcases mul_eq_zero.mp hp with hz'|he
  · exact Or.inl hz'
  · right;field_simp [hR.ne'];linear_combination he

end
end LQG.Phenomenology.ShellJunction
#print axioms LQG.Phenomenology.ShellJunction.regular_bounce_dichotomy
