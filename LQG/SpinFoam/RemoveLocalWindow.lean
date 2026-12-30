import LQG.SpinFoam.ReggeMovingTail
import LQG.SpinFoam.ReggeCoreComparison

/-! Removing the Gaussian from an ordinary localized 44-dimensional
oscillatory saddle. The small-regulator / large-spin exchange is earned
from an m- and regulator-uniform true-kernel shell error AND an O_R(s)
core error; pointwise dominated convergence on the full space would not
imply this step. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Function Filter Set MeasureTheory Metric KernelIBP Fresnel
open scoped ContDiff Topology
noncomputable section
theorem remove_regulator(I:ℝ→ℕ→ℂ)(Q:ℝ→ℂ)(L:ℂ)(d:ℝ)(pos:0<d)
    (limit:∀s>0,Tendsto (I s) atTop (𝓝 (Q s)))(abel:Tendsto Q (𝓝[>] 0) (𝓝 L))
    {C:ℝ}(c0:0≤C)(bound:∀R:ℝ,0<R→∃M:ℝ,0≤M ∧ ∀s∈Icc 0 d,∀m:ℕ,(0 < m)→‖I 0 m-I s m‖≤C/R^2+s*M):
    Tendsto (I 0) atTop (𝓝 L):=by
  rw [Metric.tendsto_nhds];intro η hp
  obtain ⟨R:ℕ,lr⟩:=exists_nat_gt (1+4*C/η)
  have c4:0≤4*C/η:=by positivity
  have r1:1<(R:ℝ):=by linarith only [lr,c4]
  have rp:0<(R:ℝ):=zero_lt_one.trans r1
  obtain ⟨M,m0,H⟩:=bound (R:ℝ) rp
  have small:C/(R:ℝ)^2<η/4:=by
    have sq:(R:ℝ)≤(R:ℝ)^2:=by nlinarith only [r1]
    have small0:4*C/η < (R:ℝ)^2:=by linarith only [lr,sq]
    apply (div_lt_iff₀ (sq_pos_of_pos rp)).mpr;linarith only [(div_lt_iff₀ hp).mp small0]
  have Hm:Tendsto (fun s:ℝ=>s*M) (𝓝[>] 0) (𝓝 0):=by
    have h:Tendsto (fun s:ℝ=>s*M) (𝓝 0) (𝓝 (0*M)):=tendsto_id.mul_const M
    simpa using h.mono_left nhdsWithin_le_nhds
  have cut:∀ᶠ s:ℝ in 𝓝[>] 0,s<d:=(eventually_lt_nhds pos).filter_mono nhdsWithin_le_nhds
  have right:∀ᶠ s:ℝ in 𝓝[>] 0,0 < s:=self_mem_nhdsWithin
  have smallM:∀ᶠ s:ℝ in 𝓝[>] 0,s*M<η/4:=Hm.eventually_lt_const (by linarith)
  obtain ⟨s,hsp,hds,hm,ha⟩:=(right.and (cut.and (smallM.and ((Metric.tendsto_nhds.mp abel) (η/4) (by linarith))))).exists
  have sp:0<s:=hsp
  filter_upwards [(Metric.tendsto_nhds.mp (limit s sp)) (η/4) (by linarith),eventually_gt_atTop (0:ℕ)] with m hv hM
  have ha':=H s ⟨sp.le,hds.le⟩ m hM
  have A:=dist_triangle (I 0 m) (I s m) (Q s)
  have B:=dist_triangle (I 0 m) (Q s) L
  rw [←dist_eq_norm] at ha'
  linarith only [ha',A,B,hv,ha,small,hm]
variable (S:CriticalConfiguration)
attribute [local irreducible] relative action
def dampMoment(p:Face→ℝ)(A:LieDomain→ℂ)(s:ℝ)(m:ℕ):ℂ:=(m:ℂ)^22*moment volume (fun x=>S.dampKernel p (s,x)) A m
theorem bare_comparison(p:Face→ℝ)(st:StationaryData p S.D)(cov:RapidityCover S.D.frame)(B:CoreCut LieDomain):
    ∃d:ℝ,0<d ∧ ∀A:LieDomain→ℂ,ContDiff ℝ ∞ A→HasCompactSupport A→tsupport A⊆closedBall 0 d→
    ∃C:ℝ,0≤C ∧ ∀R:ℝ,0<R→∃M:ℝ,0≤M ∧ ∀s∈Icc 0 d,∀m:ℕ,(0 < m)→
      ‖S.dampMoment p A 0 m-S.dampMoment p A s m‖≤C/R^2+s*M:=by
  obtain ⟨d,dp,T⟩:=S.intermediate p st cov B;refine ⟨d,dp,?_⟩;intro A a ac sub
  obtain ⟨C,c0,H⟩:=T A a ac sub;refine ⟨2*C,by positivity,?_⟩;intro R rp
  obtain ⟨M,m0,D⟩:=S.bounded_core p B A a ac R rp;refine ⟨M,m0,?_⟩;intro s hs m hm
  let core(s:ℝ):ℂ:=(m:ℂ)^22*B.core volume (fun x=>S.dampKernel p (s,x)) A m (zoom m*R)
  have Q(t:ℝ)(ht:t∈Icc 0 d):‖S.dampMoment p A t m-core t‖≤C/R^2:=by simpa only [dampMoment,core,mul_sub] using H t ht m hm R rp
  have CC:‖core 0-core s‖ ≤ s*M:=by simpa only [core,S.dampKernel_zero p,mul_sub] using D s hs.1 m hm
  have q0:=Q 0 ⟨le_rfl,dp.le⟩;have qs:=Q s hs
  rw [←dist_eq_norm] at q0 qs CC ⊢
  have t1:=dist_triangle (S.dampMoment p A 0 m) (core 0) (core s)
  have t2:=dist_triangle (S.dampMoment p A 0 m) (core s) (S.dampMoment p A s m)
  rw [dist_comm (core s) (S.dampMoment p A s m)] at t2
  rw [show 2*C/R^2=2*(C/R^2) by ring]
  linarith only [t1,t2,q0,qs,CC]
#print axioms remove_regulator
#print axioms bare_comparison
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
