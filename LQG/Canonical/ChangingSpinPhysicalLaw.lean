import LQG.Canonical.ChangingSpinTightSections
import LQG.Canonical.ChangingSpinStrongSection
import LQG.Canonical.ChangingSpinPositiveReturn
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
def boundedPoisson(c r:ℝ)(hr:0<r):BoundedContinuousFunction ℝ ℝ:=BoundedContinuousFunction.ofNormedAddCommGroup (poisson c r) (by
  have den:Continuous (fun t:ℝ=>(t-c)^2+r^2):=((continuous_id.sub continuous_const).pow 2).add continuous_const
  exact (continuous_const (y:=r)).div den (fun t=>(add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hr)).ne')) (1/r) (fun t=>by rw [Real.norm_eq_abs,abs_of_pos (poisson_pos c t hr)];exact poisson_top c t hr)
theorem depth_cluster_stieltjes(g:ℝ)(μ:ProbabilityMeasure ℝ){k:ℕ→ℕ}(hk:StrictMono k)(hμ:Tendsto (fun n=>depthLaw g (k n)) atTop (𝓝 μ)):Stieltjes g μ:=by
  intro c r hr
  obtain ⟨u,hu⟩:=all_sources g c r hr (ket [])
  let z:=spectralZ c r
  have lim: Tendsto (fun n=>finiteGreen g (depthCut (k n)) z (ket [])) atTop (𝓝 u):=(principal_resolvent g c r hr _ u hu).comp (depth_cofinal.comp hk.tendsto_atTop)
  have ev:Tendsto (fun n=>finiteGreen g (depthCut (k n)) z (ket []) []) atTop (𝓝 (u [])):=by simpa only [ket_eval] using (tendsto_const_nhds (x:=ket [])).inner (𝕜:=ℂ) lim
  have ii:=Complex.continuous_im.continuousAt.tendsto.comp ev
  have ww:=(ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) (boundedPoisson c r hr)
  change Tendsto (fun n=>∫t,poisson c r t ∂(depthLaw g (k n):Measure ℝ)) atTop (𝓝 (∫t,poisson c r t ∂(μ:Measure ℝ))) at ww
  have e(n:ℕ):(∫t,poisson c r t ∂(depthLaw g (k n):Measure ℝ))=(finiteGreen g (depthCut (k n)) z (ket []) []).im:=section_poisson g c r hr _ _
  simp_rw [e] at ww;exact ⟨u,hu,tendsto_nhds_unique ii ww⟩
theorem physical_bare_law(g:ℝ):∃μ:ProbabilityMeasure ℝ, Stieltjes g μ ∧ (μ:Measure ℝ)≪volume:=by
  obtain ⟨μ,k,hk,h⟩:=physical_limit_point g
  have st:=depth_cluster_stieltjes g μ hk h;exact ⟨μ,st,bare_ac g _ st⟩
theorem physical_clock_decay(g:ℝ)(hg:0<g):∃μ:ProbabilityMeasure ℝ, Stieltjes g μ ∧ ret μ 0≠0 ∧ Tendsto (ret μ) (cocompact ℝ) (𝓝 0):=by
  obtain ⟨μ,st,_⟩:=physical_bare_law g;exact ⟨μ,st,positive_clock_signal g hg _ st⟩
#print axioms depth_cluster_stieltjes
#print axioms physical_bare_law
#print axioms physical_clock_decay
end
end LQG.Canonical.ChangingSpinTree
