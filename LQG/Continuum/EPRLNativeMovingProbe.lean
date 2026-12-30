import LQG.Continuum.EPRLNativeFullChartBase

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open Complex Filter
open scoped Topology
set_option maxHeartbeats 500000

/-- A genuinely re-centred physical internal-coordinate probe varies
smoothly with the existing configuration. Its mixed derivative equals
the literal full chart Hessian on the probe velocity, because the
original internal first variation already vanishes at the reference. -/
theorem moving_probe_mixed_zero {F:FullLocalDomain→ℂ} (hF:ContDiffAt ℝ 2 F 0)
    (v:FullLocalDomain) (g:∀ p:LieDomain,fderiv ℝ F 0 (0,p)=0)
    (h:∀ p:LieDomain,hessian F v (0,p)=0)
    {P:ℝ×ℝ→FullLocalDomain} (hP:ContDiffAt ℝ 2 P 0)
    (base:∀ t,P (t,0)=t • v)
    (bound:∀ t s,(P (t,s)).1=t • v.1):
    deriv (fun t:ℝ=>(deriv (fun s:ℝ=>F (P (t,s))) 0).im) 0=0:=by
  let A:ℝ→FullLocalDomain→L[ℝ] ℂ:=fun t=>fderiv ℝ F (t • v)
  let Z:ℝ→FullLocalDomain:=fun t=>fderiv ℝ P (t,0) (0,1)
  have A1:HasDerivAt A (hessian F v) 0:=by
    have d:=hF.fderiv_right (m:=1) (by decide)
    have d':HasFDerivAt (fderiv ℝ F) (hessian F) ((0:ℝ) • v):=by simpa only [zero_smul] using d.differentiableAt_one.hasFDerivAt
    have H:=d'.comp_hasDerivAt 0 (line_derivative v 0)
    change HasDerivAt A ((hessian F) v) 0 at H
    exact H
  have Zs:DifferentiableAt ℝ Z 0:=by
    have hQ:ContDiffAt ℝ 1 (fderiv ℝ P) 0:=hP.fderiv_right (by decide)
    have hs:ContDiffAt ℝ 1 (fun t:ℝ=>(t,(0:ℝ))) 0:=contDiffAt_id.prodMk contDiffAt_const
    let L:ℝ→ℝ×ℝ:=fun t=>(t,0)
    have hh:ContDiffAt ℝ 1 (fderiv ℝ P) (L 0):=hQ
    have hc:ContDiffAt ℝ 1 ((fderiv ℝ P) ∘ L) 0:=hh.comp 0 hs
    exact (hc.differentiableAt_one.clm_apply (differentiableAt_const ((0,1):ℝ×ℝ)))
  have hnear:∀ᶠ t in 𝓝 (0:ℝ),ContDiffAt ℝ 2 P (t,0) ∧ ContDiffAt ℝ 2 F (t • v):=by
    have h1:Tendsto (fun t:ℝ=>(t,(0:ℝ))) (𝓝 0) (𝓝 0):=(continuousAt_id.prodMk continuousAt_const).tendsto
    have h2:Tendsto (fun t:ℝ=>t • v) (𝓝 0) (𝓝 0):=by simpa using (line_derivative v 0).continuousAt.tendsto
    filter_upwards [h1.eventually (hP.eventually (by decide)),h2.eventually (hF.eventually (by decide))] with t a b
    exact ⟨a,b⟩
  have H (t:ℝ) (hp:ContDiffAt ℝ 2 P (t,0)):HasDerivAt (fun s:ℝ=>P (t,s)) (Z t) 0:=by
    have ht:HasDerivAt (fun s:ℝ=>(t,s)) (0,1) 0:=(hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact (hp.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 ht
  have hZ:∀ᶠ t in 𝓝 0,(Z t).1=0:=by
    filter_upwards [hnear] with t ht
    have D:HasDerivAt (fun s:ℝ=>(P (t,s)).1) (Z t).1 0:=(H t ht.1).fst
    simp_rw [bound] at D
    exact D.unique (hasDerivAt_const _ _)
  have Z0:(Z 0).1=0:=hZ.self_of_nhds
  have Zd:(deriv Z 0).1=0:=by
    have hd:HasDerivAt (fun t:ℝ=>(Z t).1) (deriv Z 0).1 0:= (ContinuousLinearMap.fst ℝ BoundaryDomain LieDomain).hasFDerivAt.comp_hasDerivAt 0 Zs.hasDerivAt
    have he:(fun t:ℝ=>(Z t).1)=ᶠ[𝓝 0](fun _=>0):=hZ
    have hj:deriv (fun t:ℝ=>(Z t).1) 0=0:=he.deriv_eq.trans (deriv_const _ _)
    exact hd.deriv.symm.trans hj
  have eq: (fun t:ℝ=>deriv (fun s:ℝ=>F (P (t,s))) 0)=ᶠ[𝓝 0] (fun t=>A t (Z t)):=by
    filter_upwards [hnear] with t ht
    have hd:DifferentiableAt ℝ F (P (t,0)):=by rw [base];exact ht.2.differentiableAt (by decide)
    have HH:= hd.hasFDerivAt.comp_hasDerivAt 0 (H t ht.1)
    rw [base] at HH
    exact HH.deriv
  have z0Eq:Z 0=(0,(Z 0).2):=Prod.ext Z0 rfl
  have zdEq:deriv Z 0=(0,(deriv Z 0).2):=Prod.ext Zd rfl
  have d:=A1.clm_apply Zs.hasDerivAt
  have d0:HasDerivAt (fun t=>A t (Z t)) 0 0:=by
    apply d.congr_deriv
    rw [z0Eq,zdEq,h]
    simp [A,zero_smul,g]
  have hi2:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 d0
  have eq':(fun t:ℝ=>(deriv (fun s:ℝ=>F (P (t,s))) 0).im)=ᶠ[𝓝 0] (fun t=>(A t (Z t)).im):=eq.mono fun t ht=>congrArg Complex.im ht
  exact eq'.deriv_eq.trans hi2.deriv

#print axioms moving_probe_mixed_zero
end
end LQG.Continuum.EPRLNativeFullChart
